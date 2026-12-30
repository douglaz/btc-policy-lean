"""The harness's TLS 1.3 identities, in the certificate profile of docs/f74-wire-profiles.md:
a fresh Ed25519 key in a self-signed X.509 certificate, bound to a sealed secp256k1 key by
one extension."""
import datetime
import http.client
import os
import re
import shutil
import socket
import ssl
import subprocess
import time

from cryptography import x509
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import ed25519

import ceremony as c
from ceremony import insist

BINDING = x509.ObjectIdentifier("2.25.270205548249704595419336065827323936178")
BINDING_DER = "0614698396c7d985c6d48ac9f088ccc6a29b8ad9fb32"
CHANNEL = "btc-policy/tls-channel-binding/v0"
COORDINATOR = "btc-policy/tls-coordinator-binding/v0"
RAW = (serialization.Encoding.Raw, serialization.PublicFormat.Raw)
PREHASHED = c.utils.Prehashed(c.hashes.SHA256())
# TLS record types: change_cipher_spec, alert, handshake, application_data.
CCS, ALERT, HANDSHAKE, DATA = 20, 21, 22, 23


def compact(scalar, digest, high=False):
    """The RFC 6979 secp256k1 signature as 64 bytes, r then s, with s low unless `high`."""
    r, s = c.utils.decode_dss_signature(c.key(scalar).sign(digest, c.ec.ECDSA(PREHASHED, deterministic_signing=True)))
    s = max(s, c.ORDER - s) if high else min(s, c.ORDER - s)
    return r.to_bytes(32, "big") + s.to_bytes(32, "big")


def certificate(key, proof=None, algorithm=None, **options):
    """The self-signed certificate of TLS key `key`, with `proof` as its binding extension."""
    subject = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, "btc-policy-node")])
    builder = (x509.CertificateBuilder().subject_name(subject).issuer_name(subject)
               .public_key(key.public_key()).serial_number(1)
               .not_valid_before(datetime.datetime(1970, 1, 1))
               .not_valid_after(datetime.datetime(9999, 12, 31, 23, 59, 59)))
    if proof is not None:
        builder = builder.add_extension(x509.UnrecognizedExtension(BINDING, proof), critical=False)
    return builder.sign(key, algorithm, **options)


def tlv(tag, *parts, long=False):
    """One DER element. `long` gives a length below 128 the long form, which DER refuses."""
    body = b"".join(parts)
    size = len(body).to_bytes(1 if len(body) < 256 else 2, "big")
    return bytes([tag]) + (size if len(body) < 128 and not long else bytes([0x80 + len(size)]) + size) + body


DATES = ((0x17, b"700101000000Z"), (0x18, b"99991231235959Z"))


def written(key, proof, name="btc-policy-node", critical=b"", long=None, unused=False, dates=DATES):
    """The bound certificate of `key` written out by hand, so that a caller can spell one element
    in BER: a stated `critical` flag, a `long` length of the subject or the key, an `unused` bit in the
    signature that is set. `dates` gives each validity date's tag and text. A shorter subject `name`
    keeps it at 324 bytes."""
    algorithm = tlv(0x30, bytes.fromhex("06032b6570"))
    named = lambda text, long=False: tlv(0x30, tlv(0x31, tlv(0x30, bytes.fromhex("0603550403"), tlv(0x0c, text.encode()))),
                                         long=long)
    signed = tlv(0x30, bytes.fromhex("a003020102020101"), algorithm, named("btc-policy-node"),
                 tlv(0x30, *(tlv(*date) for date in dates)), named(name, long == "subject"),
                 tlv(0x30, algorithm, tlv(0x03, b"\0", key.public_key().public_bytes(*RAW)), long=long == "key"),
                 tlv(0xa3, tlv(0x30, tlv(0x30, bytes.fromhex(BINDING_DER), critical, tlv(0x04, proof)))))
    *start, last = key.sign(signed)
    return tlv(0x30, signed, algorithm, tlv(0x03, bytes([unused, *start, last | unused])))


def elements(body):
    """The (tag, contents) of each DER element of `body` in turn."""
    found = []
    while body:
        size, at = body[1], 2
        if size >= 0x80:
            at += size - 0x80
            size = int.from_bytes(body[2:at], "big")
        found.append((body[0], body[at:at + size]))
        body = body[at + size:]
    return found


def dated(der):
    """Whether both validity dates of a certificate are `WIR-39` step 1's: one of two exact forms, a
    real Gregorian date from year 1 and a time of day with no second 60."""
    signed = elements(elements(elements(der)[0][1])[0][1])
    for tag, text in elements(signed[4][1]):
        form = {0x17: rb"[0-9]{12}Z", 0x18: rb"[0-9]{14}Z"}.get(tag)
        if form is None or not re.fullmatch(form, text):
            return False
        digits = text[:-1].decode()
        if tag == 0x17:
            digits = ("20" if digits[:2] < "50" else "19") + digits
        try:
            datetime.datetime(*(int(digits[a:b]) for a, b in ((0, 4), (4, 6), (6, 8), (8, 10), (10, 12), (12, 14))))
        except ValueError:
            return False
    return True


class Identity:
    """An Ed25519 TLS key, fresh unless `seed` fixes it, and its certificate. With `tag`, the
    certificate is bound to the sealed key `scalar` under the manifest hash; without one it is
    bound to nothing. With `folder`, both are stored there for a TLS context."""

    def __init__(self, folder=None, name=None, manifest=None, tag=None, scalar=None, seed=None, **signing):
        key = ed25519.Ed25519PrivateKey.from_private_bytes(seed) if seed else ed25519.Ed25519PrivateKey.generate()
        self.public = key.public_key().public_bytes(*RAW)
        self.proof = tag and compact(scalar, c.tagged(tag, bytes.fromhex(manifest) + self.public), **signing)
        made = certificate(key, self.proof)
        self.der = made.public_bytes(serialization.Encoding.DER)
        if folder is not None:
            self.file = folder / f"{name}.pem"
            c.write_private(self.file, (made.public_bytes(serialization.Encoding.PEM) + key.private_bytes(
                serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8,
                serialization.NoEncryption())).decode())

    def context(self, server=False):
        return context(self.file, server)


def context(file=None, server=False):
    """A TLS 1.3 context that validates no chain. The caller checks the binding itself."""
    made = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER if server else ssl.PROTOCOL_TLS_CLIENT)
    made.minimum_version = ssl.TLSVersion.TLSv1_3
    made.check_hostname = False
    made.verify_mode = ssl.CERT_NONE
    if file is not None:
        made.load_cert_chain(file)
    return made


def bound(der, manifest, tag, point):
    """Whether a DER certificate holds `point`'s binding signature over its own Ed25519 key."""
    certificate = x509.load_der_x509_certificate(der)
    key = certificate.public_key()
    try:
        proof = certificate.extensions.get_extension_for_oid(BINDING).value.value
    except x509.ExtensionNotFound:
        return False
    if not isinstance(key, ed25519.Ed25519PublicKey) or len(proof) != 64:
        return False
    r, s = int.from_bytes(proof[:32], "big"), int.from_bytes(proof[32:], "big")
    digest = c.tagged(tag, bytes.fromhex(manifest) + key.public_bytes(*RAW))
    try:
        c.ec.EllipticCurvePublicKey.from_encoded_point(c.ec.SECP256K1(), point).verify(
            c.utils.encode_dss_signature(r, s), digest, c.ec.ECDSA(PREHASHED))
    except InvalidSignature:
        return False
    return s <= c.ORDER // 2


class Pinned(http.client.HTTPSConnection):
    """An HTTPS connection that sends nothing until the endpoint's certificate passes `check`."""

    def __init__(self, host, port, made, check):
        super().__init__(host, port, timeout=15, context=made)
        self.check = check

    def connect(self):
        super().connect()
        insist(self.check(self.sock.getpeercert(True)), "endpoint certificate is not bound to its sealed key")


def exchange(connection, method, path, body=None, headers=None):
    """One request on `connection`: status and body."""
    try:
        connection.request(method, path, body, headers or {})
        result = connection.getresponse()
        return result.status, result.read()
    finally:
        connection.close()


def dropped(made, address, request, within=2.0, source=None):
    """Send `request` over TLS and report whether the node closed the connection with no
    response byte inside `within` seconds. A request without its body shows the node did not
    wait for one."""
    start = time.monotonic()
    with socket.create_connection(address, timeout=within, source_address=source and (source, 0)) as plain:
        try:
            with made.wrap_socket(plain) as secure:
                secure.sendall(request)
                answer = secure.recv(4096)
        except TimeoutError:
            return False
        except (ssl.SSLError, ConnectionError):
            answer = b""
    return answer == b"" and time.monotonic() - start < within


def static_hosts(folder, table):
    """Make `table`, address by host name, the only source of host names in this private mount
    namespace: a hosts file, `files` as the one lookup service, and no name service cache
    daemon to answer first."""
    hosts, switch = folder / "hosts", folder / "nsswitch.conf"
    hosts.write_text("".join(f"{address} {name}\n" for name, address in table.items()))
    switch.write_text("hosts: files\n")
    caches = {os.path.realpath(cache) for cache in ("/run/nscd", "/var/run/nscd") if os.path.isdir(cache)}
    for arguments in (("--bind", hosts, "/etc/hosts"), ("--bind", switch, "/etc/nsswitch.conf"),
                      *(("-t", "tmpfs", "tmpfs", cache) for cache in sorted(caches))):
        subprocess.run([shutil.which("mount"), *map(str, arguments)], env={}, check=True, capture_output=True,
                       timeout=30)


def records(stream):
    """The (type, length) of each TLS record in one direction of a connection, or None when
    the bytes are not TLS records. A connection cut short may end inside its last record."""
    found, at = [], 0
    while at < len(stream):
        kind, size = stream[at], int.from_bytes(stream[at + 3:at + 5], "big")
        if kind not in (CCS, ALERT, HANDSHAKE, DATA) or stream[at + 1:at + 2] not in (b"\x03", b""):
            return None
        found.append((kind, size))
        at += 5 + size
    return found


def sealed(stream):
    """Whether one direction of a connection is empty or a TLS 1.3 flight: one plaintext
    hello, then only the compatibility change_cipher_spec and encrypted records."""
    found = records(stream)
    return found is not None and all(
        kind == (HANDSHAKE if index == 0 else DATA) or (index, kind, size) == (1, CCS, 1)
        for index, (kind, size) in enumerate(found))


READS = ("/pending", "/events?since=0", "/healthz")
POST = "POST {} HTTP/1.1\r\n{}Content-Type: text/plain\r\nContent-Length: 2048\r\n\r\n"


def callers(folder, manifest, coordinator, member):
    """TLS contexts by caller: None for no certificate, the coordinator's, one member's, a
    stranger's bound by an unsealed key, and one bound by nothing."""
    sealed_by = {"coordinator": (COORDINATOR, coordinator), "member": (CHANNEL, member),
                 "stranger": (CHANNEL, c.secret([]))}
    made = {who: Identity(folder, who, manifest, tag, scalar).context() for who, (tag, scalar) in sealed_by.items()}
    return made | {None: context(), "unbound": Identity(folder, "unbound").context()}


def raw_read(connection, path, header=""):
    """The exact response bytes of one GET on a fresh connection."""
    return raw_exchange(connection, f"GET {path} HTTP/1.1\r\n{header}\r\n".encode())


def raw_exchange(connection, request):
    """The exact bytes that answer `request` on a fresh connection, until the node ends it."""
    try:
        connection.connect()
        connection.sock.sendall(request)
        chunks = []
        while data := connection.sock.recv(65536):
            chunks.append(data)
        return b"".join(chunks)
    finally:
        connection.close()


def unauthenticated(connect, others=()):
    """Every read route answers a caller with no credential, a wrong one or one of `others`, a
    member's certificate, a stranger's or an unbound one with the same bytes: 401 and no body.
    `connect` opens a connection to one signer as the named caller."""
    headers = ["", f"Authorization: Bearer {os.urandom(32).hex()}\r\n", *others]
    answers = {raw_read(connect(None), path, header) for path in READS for header in headers}
    answers |= {raw_read(connect(who), path) for path in READS for who in ("member", "stranger", "unbound")}
    insist(len(answers) == 1, f"unauthenticated reads differ: {sorted(answers)[:2]}")
    answer, = answers
    head, _, body = answer.partition(b"\r\n\r\n")
    insist(head.startswith(b"HTTP/1.1 401 ") and b"Content-Length: 0" in head and body == b"",
           f"unauthenticated read was not an empty 401: {answer[:80]}")
    return answer


def admission(address, contexts, bearer):
    """/channel serves a member's certificate only and /sign the coordinator's only. Any other
    caller, with or without the read credential, is dropped once its request line is read.
    Each request here stops before its body, so a drop inside two seconds read none of it."""
    header = f"Authorization: Bearer {bearer}\r\n"
    refused = [("/channel", who) for who in ("unbound", "stranger", None, "coordinator")] + \
              [("/sign", who) for who in ("unbound", "stranger", None, "member")]
    for path, who in refused:
        for extra in ("", header):
            insist(dropped(contexts[who], address, POST.format(path, extra).encode()),
                   f"not dropped before its body: {path} from {who or 'no certificate'}")
    for path, who in (("/channel", "member"), ("/sign", "coordinator")):
        insist(not dropped(contexts[who], address, POST.format(path, "").encode()),
               f"dropped though its own caller sent it: {path}")
        insist(dropped(contexts[who], address, POST.format(path, header).encode()),
               f"read credential was accepted on a write route: {path}")
