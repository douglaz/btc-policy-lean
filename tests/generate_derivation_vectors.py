"""Published hash and BIP32 examples and implementation-diverse public derivation vectors."""

from hashlib import sha256, sha512
import hmac
import os
from pathlib import Path
import re
import sys

from Crypto.Hash import RIPEMD160
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import ec


ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
HARDENED = 1 << 31


def row(label, kind, *inputs, expected):
    return "\t".join((label, kind, *inputs, expected)) + "\n"


def hash160(message):
    return RIPEMD160.new(sha256(message).digest()).digest()


def hash_vectors():
    # NIST SHA-512 examples and a long message, with the FIPS 180-4 algorithm.
    yield row("sha512-abc", "sha512", b"abc".hex(), expected=(
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
        "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"))
    message = (b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
               b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")
    yield row("sha512-two-block", "sha512", message.hex(), expected=(
        "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
        "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"))
    yield row("sha512-million-a", "sha512-a", "1000000", expected=(
        "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb"
        "de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"))
    for length in (0, 111, 112, 127, 128, 239, 240):
        message = bytes(range(length))
        yield row(f"sha512-padding-{length}", "sha512", message.hex(),
                  expected=sha512(message).hexdigest())

    # RFC 4231 sections 4.2–4.8. Case 5 publishes only the first 16 bytes.
    hmac_cases = (
        (b"\x0b" * 20, b"Hi There",
         "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cde"
         "daa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854"),
        (b"Jefe", b"what do ya want for nothing?",
         "164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea250554"
         "9758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737"),
        (b"\xaa" * 20, b"\xdd" * 50,
         "fa73b0089d56a284efb0f0756c890be9b1b5dbdd8ee81a3655f83e33b2279d39"
         "bf3e848279a722c806b485a47e67c807b946a337bee8942674278859e13292fb"),
        (bytes(range(1, 26)), b"\xcd" * 50,
         "b0ba465637458c6990e5a8c5f61d4af7e576d97ff94b872de76f8050361ee3db"
         "a91ca5c11aa25eb4d679275cc5788063a5f19741120c4f2de2adebeb10a298dd"),
        (b"\x0c" * 20, b"Test With Truncation", "415fad6271580a531d4179bc891d87a6"),
        (b"\xaa" * 131, b"Test Using Larger Than Block-Size Key - Hash Key First",
         "80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f352"
         "6b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598"),
        (b"\xaa" * 131,
         b"This is a test using a larger than block-size key and a larger than block-size data. "
         b"The key needs to be hashed before being used by the HMAC algorithm.",
         "e37b6a775dc87dbaa4dfa9f96e5e3ffddebd71f8867289865df5a32d20cdc944"
         "b6022cac3c4982b10d5eeb55c3e4de15134676fb6de0446065c97440fa8c6a58"),
    )
    for number, (key, message, digest) in enumerate(hmac_cases, 1):
        if not hmac.digest(key, message, "sha512").hex().startswith(digest):
            raise ValueError(f"RFC 4231 transcription disagrees with Python at case {number}")
        yield row(f"rfc4231-{number}", "hmac", key.hex(), message.hex(), str(len(digest) // 2),
                  expected=digest)

    # The designers' RIPEMD-160 test vectors, including their million-byte example.
    ripemd_cases = (
        (b"", "9c1185a5c5e9fc54612808977ee8f548b2258d31"),
        (b"a", "0bdc9d2d256b3ee9daae347be6f4dc835a467ffe"),
        (b"abc", "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"),
        (b"message digest", "5d0689ef49d2fae572b881b123a85ffa21595f36"),
        (b"abcdefghijklmnopqrstuvwxyz", "f71c27109c692c1b56bbdceb5b9d2865b3708dbc"),
        (b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "12a053384a9c0c88e405a06c27dcf49ada62eb2b"),
        (b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", "b0e20b6e3116640286ed3a87a5713079b21f5189"),
        (b"1234567890" * 8, "9b752e45573d4b39f4dbd3323cab82bf63326bfb"),
    )
    for number, (message, digest) in enumerate(ripemd_cases, 1):
        if RIPEMD160.new(message).hexdigest() != digest:
            raise ValueError(f"RIPEMD-160 transcription disagrees with Python at case {number}")
        yield row(f"ripemd160-{number}", "ripemd160", message.hex(), expected=digest)
    yield row("ripemd160-million-a", "ripemd160-a", "1000000",
              expected="52783243c1697bdbe16d37f97f68f08325dc1528")


def decode_base58(text):
    value = 0
    for digit in text:
        value = value * 58 + ALPHABET.index(digit)
    zeroes = len(text) - len(text.lstrip("1"))
    return bytes(zeroes) + value.to_bytes((value.bit_length() + 7) // 8, "big")


def encode_base58check(payload):
    encoded = payload + sha256(sha256(payload).digest()).digest()[:4]
    value = int.from_bytes(encoded, "big")
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(ALPHABET[digit])
    return "1" * (len(encoded) - len(encoded.lstrip(b"\0"))) + "".join(reversed(digits))


def extended_fields(encoded):
    raw = decode_base58(encoded)
    if len(raw) != 82 or sha256(sha256(raw[:78]).digest()).digest()[:4] != raw[78:]:
        raise ValueError(f"invalid reference extended public key: {encoded}")
    return ":".join((encoded, raw[45:78].hex(), raw[13:45].hex(), str(raw[4]),
                     raw[5:9].hex(), str(int.from_bytes(raw[9:13], "big"))))


def bip32_vectors():
    document = (Path(os.environ["BIP_VECTORS"]) / "bip-0032.mediawiki").read_text()
    sections = re.split(r"(?m)^===Test vector ([1-5])===\s*$", document)
    if sections[1::2] != list("12345"):
        raise ValueError("expected BIP32 published vectors 1 through 5")
    for number, section in zip(sections[1:8:2], sections[2:9:2], strict=True):
        chain = re.findall(r"(?m)^\* Chain (m\S*)\n\*\* ext pub: (\S+)$", section)
        chain = [(path.replace("<sub>H</sub>", "h"), key) for path, key in chain]
        if len(chain) != {"1": 6, "2": 6, "3": 2, "4": 3}[number]:
            raise ValueError(f"BIP32 vector {number} public chain length changed")
        for step, ((parent_path, parent), (path, child)) in enumerate(zip(chain, chain[1:]), 1):
            if parent_path != path.rsplit("/", 1)[0]:
                raise ValueError(f"BIP32 vector {number} skips a path step")
            segment = path.rsplit("/", 1)[1]
            hardened = segment.endswith("h")
            index = int(segment.removesuffix("h")) + (HARDENED if hardened else 0)
            yield row(f"bip32-{number}-{step}", "child", parent, str(index),
                      expected="not-derivable" if hardened else extended_fields(child))

    # Include public versions even with invalid key bytes, and the compressed-key entry
    # whose version is unknown. Private version/key examples are outside the interface.
    invalid_section = sections[10].split("\n==Acknowledgements==", 1)[0]
    invalid = re.findall(r"(?m)^\* (\S+) \(", invalid_section)
    public = [text for text in invalid if text.startswith("xpub") or
              not text.startswith("xprv") and decode_base58(text)[45] in (2, 3)]
    if len(invalid) != 16 or len(public) != 7:
        raise ValueError("BIP32 vector 5 public invalid inventory changed")
    for number, encoded in enumerate(public, 1):
        yield row(f"bip32-5-{number}", "invalid", encoded, expected="refused")


def point(scalar):
    return ec.derive_private_key(scalar, ec.SECP256K1()).public_key().public_bytes(
        serialization.Encoding.X962, serialization.PublicFormat.CompressedPoint)


def index_bytes(index):
    return index.to_bytes(4, "big")


def child_private(scalar, code, index):
    digest = hmac.digest(code, point(scalar) + index_bytes(index), "sha512")
    tweak = int.from_bytes(digest[:32], "big")
    child = (tweak + scalar) % ORDER
    if tweak >= ORDER or child == 0:
        raise ValueError("fixture contains an unusable child")
    return child, digest[32:]


def generated_vectors():
    for number, scalar in enumerate((1, 2, 13, 0x123456789ABCDEF, ORDER - 1), 1):
        key = point(scalar)
        yield row(f"hash160-point-{number}", "hash160", key.hex(), expected=hash160(key).hex())

    scalar = 13
    parent = point(scalar)
    zero = bytes(32)
    for label, key, tweak, expected in (
        ("zero", parent, zero, parent.hex()),
        ("order", parent, ORDER.to_bytes(32, "big"), "not-derivable"),
        ("infinity", parent, (ORDER - scalar).to_bytes(32, "big"), "not-derivable"),
        ("above-order", parent, (ORDER + 1).to_bytes(32, "big"), "not-derivable"),
        ("length", parent, bytes(33), "bad-tweak-length"),
        ("short", parent, bytes(31), "bad-tweak-length"),
        ("point-length", parent[:-1], zero, "bad-key-length"),
        ("point-prefix", b"\x04" + parent[1:], zero, "bad-key-prefix"),
        ("off-curve", b"\x02" + (7).to_bytes(32, "big"), zero, "key-not-on-curve"),
    ):
        yield row(f"tweak-{label}", "tweak", key.hex(), tweak.hex(), expected=expected)

    for label, version, scalar, prefix, indices in (
        ("fixed", b"\x04\x88\xb2\x1e", 13, [7, 3], [0, HARDENED - 1]),
        ("long", b"\x04\x35\x87\xcf", 29, list(range(20)), [0x7FFFFFFE, 16]),
    ):
        code = sha256(label.encode("ascii")).digest()
        root = encode_base58check(version + bytes(9) + code + point(scalar))
        for index in prefix:
            scalar, code = child_private(scalar, code, index)
        fingerprint = hash160(point(scalar))[:4]
        children = []
        for index in indices:
            child, child_code = child_private(scalar, code, index)
            payload = (version + bytes([len(prefix) + 1]) + fingerprint + index_bytes(index)
                       + child_code + point(child))
            children.append(extended_fields(encode_base58check(payload)))
        yield row(f"path-{label}", "path", root, ",".join(map(str, prefix)),
                  ",".join(map(str, indices)), expected=";".join(children))

    deep = encode_base58check(b"\x04\x88\xb2\x1e\xff" + bytes(8 + 32) + parent)
    yield row("child-depth-overflow", "child", deep, "0", expected="depth-overflow")
    yield row("child-hardened-at-max-depth", "child", deep, str(HARDENED), expected="not-derivable")


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: generate_derivation_vectors.py OUTPUT")
    with Path(sys.argv[1]).open("w", encoding="ascii") as output:
        for suite in (hash_vectors, bip32_vectors, generated_vectors):
            output.writelines(suite())


if __name__ == "__main__":
    main()
