"""One TLS 1.3 client handshake written by hand, for the Certificate messages no TLS library writes:
X25519, Ed25519 and TLS_CHACHA20_POLY1305_SHA256 only (RFC 8446)."""
import hashlib
import hmac
import os
import socket

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import x25519
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

RAW = (serialization.Encoding.Raw, serialization.PublicFormat.Raw)
HANDSHAKE, DATA = 22, 23


def sized(width, data):
    return len(data).to_bytes(width, "big") + data


def message(kind, body):
    return bytes([kind]) + sized(3, body)


def entry(der, extensions=b""):
    """One CertificateEntry."""
    return sized(3, der) + sized(2, extensions)


def expand(secret, label, context=b"", size=32):
    info = size.to_bytes(2, "big") + sized(1, b"tls13 " + label) + sized(1, context)
    return hmac.new(secret, info + b"\1", hashlib.sha256).digest()[:size]


def extract(salt, secret):
    return hmac.new(salt, secret, hashlib.sha256).digest()


class Records:
    """One direction's record protection."""

    def __init__(self, secret):
        self.aead, self.iv, self.count = ChaCha20Poly1305(expand(secret, b"key")), expand(secret, b"iv", size=12), 0

    def nonce(self):
        self.count += 1
        return (int.from_bytes(self.iv, "big") ^ (self.count - 1)).to_bytes(12, "big")

    def seal(self, kind, data):
        head = b"\x17\3\3" + (len(data) + 17).to_bytes(2, "big")
        return head + self.aead.encrypt(self.nonce(), data + bytes([kind]), head)

    def open(self, head, data):
        plain = self.aead.decrypt(self.nonce(), data, head).rstrip(b"\0")
        return plain[-1], plain[:-1]


def answer(address, certificates, key, request):
    """The first bytes a listener answers `request` with after a client flight whose Certificate
    message holds the list `certificates`, or b"" when it ends the connection instead."""
    with socket.create_connection(address, timeout=10) as wire, wire.makefile("rb") as stream:
        def record():
            while True:
                head = stream.read(5)
                data = stream.read(int.from_bytes(head[3:], "big"))
                if len(head) < 5 or head[0] != 20:
                    return head, data

        mine = x25519.X25519PrivateKey.generate()
        extension = lambda kind, body: kind.to_bytes(2, "big") + sized(2, body)
        hello = message(1, b"\3\3" + os.urandom(32) + sized(1, b"") + sized(2, b"\x13\3") + b"\1\0" + sized(2, (
            extension(43, b"\2\3\4") + extension(10, b"\0\2\0\x1d") + extension(13, b"\0\2\x08\x07") +
            extension(51, sized(2, b"\0\x1d" + sized(2, mine.public_key().public_bytes(*RAW)))))))
        wire.sendall(b"\x16\3\1" + sized(2, hello))
        _, reply = record()
        share = reply.index(b"\0\x33\0\x24\0\x1d\0\x20") + 8
        shared = mine.exchange(x25519.X25519PublicKey.from_public_bytes(reply[share:share + 32]))
        transcript = hello + reply
        digest = lambda: hashlib.sha256(transcript).digest()
        nothing, zeros = hashlib.sha256().digest(), bytes(32)
        secret = extract(expand(extract(zeros, zeros), b"derived", nothing), shared)
        client, server = (expand(secret, label, digest()) for label in (b"c hs traffic", b"s hs traffic"))
        inbound, flight = Records(server), b""
        # The listener's flight ends with its Finished, a message of 36 bytes.
        while flight[-36:-32] != b"\x14\0\0\x20":
            kind, data = inbound.open(*record())
            if kind != HANDSHAKE:
                raise ValueError("the listener's handshake flight was cut short")
            flight += data
        transcript += flight
        master = extract(expand(secret, b"derived", nothing), zeros)
        sending, receiving = (Records(expand(master, label, digest())) for label in (b"c ap traffic", b"s ap traffic"))
        ours = message(11, sized(1, b"") + certificates)
        transcript += ours
        signed = message(15, b"\x08\x07" + sized(2, key.sign(b" " * 64 + b"TLS 1.3, client CertificateVerify\0" + digest())))
        transcript += signed
        finished = message(20, hmac.new(expand(client, b"finished"), digest(), hashlib.sha256).digest())
        try:
            wire.sendall(Records(client).seal(HANDSHAKE, ours + signed + finished) + sending.seal(DATA, request))
            head, data = record()
            kind, plain = receiving.open(head, data) if data else (0, b"")
        except (ConnectionError, InvalidTag):
            return b""
        return plain if kind == DATA else b""
