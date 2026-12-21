"""Read published expectations and exercise the compiled Lean vector runner."""

from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

VECTORS = Path(__file__).resolve().with_name("vectors")
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


@dataclass(frozen=True)
class Case:
    label: str
    expected: str
    request: tuple[str, ...]


def case(label, expected, *request):
    return Case(label, expected, request)


def fips_sha256():
    # Standard SHA-256 examples, including the one- and two-block padding examples.
    examples = [
        (b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
         "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
        (b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
         b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
         "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
    ]
    for message, digest in examples:
        yield case(f"SHA-256 example ({len(message)} bytes)", digest, "sha", message.hex())
    yield case("SHA-256 million a", "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
               "sha-a", "1000000")
    for size in (55, 56, 63, 64, 65):
        message = bytes(range(size))
        yield case(f"SHA-256 padding ({size} bytes)", sha256(message).hexdigest(), "sha", message.hex())
    yield case("double SHA-256", check_bytes(b"public test message").hex(), "double",
               b"public test message".hex())


def framing():
    for text, expected in (("", ""), ("00aAbBcCdDeEfF", "00aabbccddeeff"),
                           ("0", "refused"), ("0g", "refused"), ("aa bb", "refused"),
                           ("é0", "refused")):
        yield case(f"hex {text!r}", expected, "hex", text)
    yield case("byte bounds preserved", "000180ff", "bytes", "0,1,128,255")
    yield case("byte overflow refused", "refused", "bytes", "0,256,255")


def specification_vectors():
    """Tagged-hash and descriptor vectors published with the pinned specification."""
    for row in json.loads((VECTORS / "wire-tagged-vectors.json").read_text())["vectors"]:
        yield case(row["source"], row["digest"], "tagged", row["tag"], row["preimage"])
    data = json.loads((VECTORS / "protocol-vectors.json").read_text())["descriptor_manifest"]
    vault = data["manifest"]["vault_descriptor"]
    yield case("WIR-34 manifest digest", data["manifest_hash"], "tagged", "btc-policy/manifest/v0", data["preimage"])
    yield case("WIR-34 wallet id", data["manifest"]["wallet_id"], "sha", vault.encode().hex())
    descriptors = [vault]
    for group in data["descriptors"]:
        descriptors.append(group["canonical"])
        descriptors.extend(value for value in group["inputs"] if "#" in value)
    for index, descriptor in enumerate(sorted(set(descriptors)), 1):
        body, checksum = descriptor.rsplit("#", 1)
        yield case(f"WIR-34 descriptor checksum {index}", checksum, "checksum", body.encode().hex())
        yield case(f"WIR-34 descriptor verification {index}", "true", "descriptor", descriptor.encode().hex())


def bip380(bips):
    vectors = (bips / "bip-0380.mediawiki").read_text().split("==Test Vectors==", 1)[1]
    checksums = vectors.split("The following tests cover key expressions:", 1)[0]
    published = re.findall(r"^\* (.*?): <tt>(.*?)</tt>$", checksums, re.M)
    if len(published) != 8 or published[0][0] != "Valid checksum":
        raise ValueError("BIP380 published checksum vectors changed")
    for label, descriptor in published:
        valid = label == "Valid checksum"
        yield case(f"BIP380 {label}", str(valid).lower(), "descriptor", descriptor.encode().hex())
        if valid:
            body, checksum = descriptor.rsplit("#", 1)
            yield case("BIP380 checksum computation", checksum, "checksum", body.encode().hex())
    yield case("BIP380 character set refusal", "refused", "checksum", "raw(Ü)".encode().hex())


def check_bytes(payload):
    return sha256(sha256(payload).digest()).digest()


def published_bytes(encoded):
    value = 0
    for char in encoded:
        value = value * 58 + B58.index(char)
    zeroes = len(encoded) - len(encoded.lstrip("1"))
    return bytes(zeroes) + value.to_bytes((value.bit_length() + 7) // 8, "big")


def encode_control(payload):
    value = int.from_bytes(payload + check_bytes(payload)[:4], "big")
    chars = []
    while value:
        value, digit = divmod(value, 58)
        chars.append(B58[digit])
    zeroes = len(payload) - len(payload.lstrip(b"\0"))
    return "1" * zeroes + "".join(reversed(chars))


def bip32(bips):
    vectors = (bips / "bip-0032.mediawiki").read_text().split("==Test Vectors==", 1)[1]
    valid, invalid = vectors.split("===Test vector 5===", 1)
    public = re.findall(r"^\*\* ext pub: (\w+)$", valid, re.M)
    private = re.findall(r"^\*\* ext prv: (\w+)$", valid, re.M)
    bad = re.findall(r"^\* (\w+) \(([^\n]+)\)$", invalid.split("==Acknowledgements==", 1)[0], re.M)
    if (len(public), len(private), len(bad)) != (17, 17, 16):
        raise ValueError("BIP32 published serialization vector counts changed")
    for index, (xpub, xprv) in enumerate(zip(public, private, strict=True), 1):
        raw = published_bytes(xpub)
        payload, checksum = raw[:-4], raw[-4:]
        if len(payload) != 78 or checksum != check_bytes(payload)[:4]:
            raise ValueError("BIP32 published public serialization changed")
        key = payload[45:].hex()
        yield case(f"BIP32 public {index}", f"xpub:{key}", "key", xpub, "xpub")
        yield case(f"BIP32 payload {index}", payload.hex(), "base58check", xpub)
        flipped = xpub[:-1] + ("2" if xpub[-1] == "1" else "1")
        yield case(f"BIP32 checksum character {index}", "refused", "key", flipped, "any")
        yield case(f"BIP32 truncated payload {index}", "refused", "key", encode_control(payload[:-1]), "any")
        yield case(f"BIP32 private key {index}", "refused", "key", xprv, "any")
        private_version = encode_control(bytes.fromhex("0488ade4") + payload[4:])
        yield case(f"BIP32 private version {index}", "refused", "key", private_version, "any")
        yield case(f"BIP32 wrong test network {index}", "refused", "key", xpub, "tpub")
        tpub = encode_control(bytes.fromhex("043587cf") + payload[4:])
        yield case(f"BIP32 test network {index}", f"tpub:{key}", "key", tpub, "tpub")
        yield case(f"BIP32 wrong main network {index}", "refused", "key", tpub, "xpub")
    for index, (encoded, reason) in enumerate(bad, 1):
        if reason.startswith("invalid pubkey 02"):
            # The curve-point check follows deserialization. Keep the published bytes visible here.
            result = "xpub:" + reason.removeprefix("invalid pubkey ")
        else:
            result = "refused"
        yield case(f"BIP32 invalid vector {index} ({reason})", result, "key", encoded, "any")

    payload = b"\0\0\x80\xff"
    encoding = encode_control(payload)
    yield case("Base58Check leading zeroes", payload.hex(), "base58check", encoding)
    yield case("Base58Check invalid character", "refused", "base58check", encoding + "0")


def main():
    bips = Path(os.environ["BIP_VECTORS"])
    groups = {
        "sha": fips_sha256,
        "hex": framing,
        "spec": specification_vectors,
        "descriptor": lambda: bip380(bips),
        "bip32": lambda: bip32(bips),
    }
    selected = sys.argv[1:] or groups.keys()
    cases = [item for group in selected for item in groups[group]()]
    request = "".join("\t".join(item.request) + "\n" for item in cases)
    run = subprocess.run([".lake/build/bin/vectors"], input=request, text=True,
                         stdout=subprocess.PIPE, check=True)
    actual = run.stdout.splitlines()
    if len(actual) != len(cases):
        raise ValueError(f"received {len(actual)} results for {len(cases)} cases")
    for item, value in zip(cases, actual, strict=True):
        if item.expected != value:
            print(f"vector mismatch: {item.label}: expected {item.expected}, got {value}", file=sys.stderr)
            return 1
    print(f"{len(cases)} vector checks passed ({', '.join(selected)})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
