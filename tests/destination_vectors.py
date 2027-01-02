"""Read public descriptor and address vectors from the pinned publications."""

from functools import reduce
from hashlib import sha256
import hmac
from pathlib import Path
import re
import runpy


FIXTURES = runpy.run_path(str(Path(__file__).with_name("destination_fixtures.py")))
BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
FIELD = (1 << 256) - (1 << 32) - 977


def public_only(descriptor):
    tokens = re.findall(rf"[{BASE58}]+", descriptor)
    return all(not token.startswith(("xprv", "tprv")) and len(token) not in (51, 52)
               for token in tokens)


def public_point(key):
    x = int.from_bytes(key[1:], "big")
    y = pow((x**3 + 7) % FIELD, (FIELD + 1) // 4, FIELD)
    return x, y if y % 2 == key[0] % 2 else FIELD - y


def add(key, tweak):
    if not tweak:
        return key
    x, y = public_point(key)
    u, v = public_point(FIXTURES["point"](tweak))
    if x == u:
        assert y == v
        slope = 3 * x * x * pow(2 * y, -1, FIELD)
    else:
        slope = (v - y) * pow((u - x) % FIELD, -1, FIELD)
    slope %= FIELD
    result = (slope**2 - x - u) % FIELD
    parity = ((slope * (x - result) - y) % FIELD) & 1
    return bytes([2 + parity]) + result.to_bytes(32, "big")


def key_at(expression, index):
    material, *steps = expression.split("]", 1)[-1].split("/")
    if not material.startswith("xpub"):
        return bytes.fromhex(material)
    packed = reduce(lambda n, c: n * 58 + BASE58.index(c), material, 0).to_bytes(82, "big")
    assert sha256(sha256(packed[:-4]).digest()).digest()[:4] == packed[-4:]
    chain, key = packed[13:45], packed[45:78]
    for step in steps:
        if step.endswith(("'", "h")):
            return None
        child = index if step == "*" else int(step)
        digest = hmac.digest(chain, key + child.to_bytes(4, "big"), "sha512")
        tweak = int.from_bytes(digest[:32], "big")
        assert tweak < FIXTURES["ORDER"]
        key, chain = add(key, tweak), digest[32:]
    return key


def split_script(descriptor):
    op, args = descriptor[:-1].split("(", 1)
    if op in {"sh", "wsh"}:
        return op, split_script(args)
    if op in {"pk", "pkh", "wpkh"}:
        return op, args
    threshold, *keys = args.split(",")
    assert op in {"multi", "sortedmulti"}
    return op, int(threshold), *keys


def descriptor_vectors(bips):
    rows = []

    def script(source, descriptor, expected, *, branch=0, index=0):
        rows.append(dict(source=source, descriptor=descriptor, script=expected, branch=branch, index=index))

    bip380 = (bips / "bip-0380.mediawiki").read_text().split("==Test Vectors==", 1)[1]
    for label, descriptor in re.findall(r"^\* (.+?): <tt>(raw\(.+?)</tt>$", bip380, re.M):
        rows.append(dict(source="BIP380", descriptor=descriptor, checksum=label == "Valid checksum"))
    keys = bip380.split("\nValid expressions:", 1)[1].split("\nInvalid expression:", 1)[0]
    for expression in re.findall(r"<tt>([^<>]+)</tt>$", keys, re.M):
        if not public_only(expression):
            continue
        descriptor = f"pk({expression})"
        if re.fullmatch(r"04[0-9a-f]{128}", expression):
            rows.append(dict(source="BIP380", descriptor=descriptor, unsupported=True))
            continue
        key = key_at(expression, 0)
        script("BIP380", descriptor, "21" + key.hex() + "ac" if key else None)

    for bip in (381, 382, 383, 386, 387, 389):
        examples = (bips / f"bip-{bip:04}.mediawiki").read_text().split("==Test Vectors==", 1)[1]
        valid, invalid = re.split(r"\nInvalid (?:descriptors|multipath descriptors)", examples, maxsplit=1, flags=re.I)
        if bip in (386, 387):
            examples = [found for line in invalid.splitlines() for found in re.findall(r"<tt>([^<]+\))</tt>$", line)]
            assert examples
            rows.extend(dict(source=f"BIP{bip}", descriptor=compressed(descriptor), unsupported=True)
                        for descriptor in examples if public_only(descriptor))
        vectors = re.findall(r"^\* <tt>([^\n]+)</tt>\n((?:\*\* <tt>[^\n]+</tt>\n)+)", valid, re.M)
        assert vectors
        for descriptor, lines in vectors:
            if not public_only(descriptor):
                continue
            source = f"BIP{bip}"
            descriptor = compressed(descriptor)
            if (re.search(r"04[0-9a-f]{128}", descriptor) or re.match(r"sh\((pkh?|multi)\(", descriptor)
                    or "sortedmulti_a" in descriptor):
                rows.append(dict(source=source, descriptor=descriptor, unsupported=True))
                continue
            expected = re.findall(r"<tt>([^\n]+)</tt>", lines)
            if bip == 389:
                for branch, expanded in enumerate(expected):
                    for index in range(3 if "*" in expanded else 1):
                        result = FIXTURES["compile_script"](split_script(expanded), lambda key: key_at(key, index))
                        script(source, descriptor, result.hex(), branch=branch, index=index)
            else:
                for index, hex_script in enumerate(expected):
                    assert re.fullmatch(r"[0-9a-f]+", hex_script), hex_script
                    script(source, descriptor, hex_script, index=index)

    key = FIXTURES["Key"](130)
    material = FIXTURES["point"](key.scalar).hex()
    for name, body, tree in (
        ("check-pk", f"c:pk_k({material})", ("pk", key)),
        ("check-pkh", f"c:pk_h({material})", ("pkh", key)),
        ("verify-check-pk", f"and_v(vc:pk_k({material}),after(16))", ("and_v", ("v", ("pk", key)), ("after", 16))),
        ("verify-check-pkh", f"and_v(vc:pk_h({material}),after(16))", ("and_v", ("v", ("pkh", key)), ("after", 16))),
        ("verify-check-nested", f"and_v(v:c:pk_h({material}),after(16))", ("and_v", ("v", ("pkh", key)), ("after", 16))),
    ):
        script(name, f"wsh({body})", FIXTURES["script_at"](("wsh", tree)).hex())
    return rows


INTERNAL = bytes.fromhex("0250929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0")


def compressed(descriptor):
    """The reader takes no x-only key. A `tr` reads the x coordinate alone, so either parity gives the same script."""
    return re.sub(r"(?<![0-9a-f])([0-9a-f]{64})(?![0-9a-f])", r"02\1", descriptor)


def tagged(tag, message):
    tag = sha256(tag.encode()).digest()
    return sha256(tag + tag + message).digest()


def one_leaf(script):
    """The output of `tr(INTERNAL,script)`."""
    size = bytes([len(script)]) if len(script) < 253 else b"\xfd" + len(script).to_bytes(2, "little")
    leaf = tagged("TapLeaf", b"\xc0" + size + script)
    tweak = int.from_bytes(tagged("TapTweak", INTERNAL[1:] + leaf), "big")
    return b"\x51\x20" + add(INTERNAL, tweak)[1:]


def miniscripts(bips):
    """BIP-379's scripts and refusals in both contexts."""
    folder = bips / "bip-0379"
    keys = {chr(64 + scalar): FIXTURES["point"](scalar).hex() for scalar in range(1, 27)}
    for name, props, context in (("scripts_from_rust.tsv", "props_from_rust.tsv", "wsh"),
                                 ("scripts_from_rust_tap.tsv", "props_from_rust_tap.tsv", "tr"),
                                 ("invalid.txt", None, "wsh")):
        # The type table has nothing on mixed timelocks. BIP-379 forbids them on one way to spend.
        mixed = {row[0] for row in map(str.split, (folder / props).read_text().splitlines())
                 if row[5:6] == ["true"]} if props else set()
        for line in (folder / name).read_text().splitlines():
            text, *script = line.split()
            refused = not script or script == ["ERR"] or text in mixed
            body = re.sub(r"\b[A-Z]\b", lambda key: keys[key[0]], text)
            row = dict(source=f"BIP379 {name}", branch=0, index=0,
                       descriptor=f"tr({INTERNAL.hex()},{body})" if context == "tr" else f"wsh({body})")
            if refused:
                yield row | dict(unsupported=True)
            else:
                script = bytes.fromhex(script[0])
                yield row | dict(script=(one_leaf(script) if context == "tr" else
                                         b"\0\x20" + sha256(script).digest()).hex())


def address_vectors(bips):
    def published(bip):
        text = (bips / f"bip-{bip:04}.mediawiki").read_text()
        section = text.split("The following list gives valid segwit addresses", 1)[1]
        section = section.split("The following list gives invalid segwit addresses", 1)[0]
        return [(address.lower(), script) for address, script in
                re.findall(r"^\* <tt>([^<]+)</tt>: <tt>([0-9a-f]+)</tt>$", section, re.M)]

    current = {script: address for address, script in published(350)}
    for bip in (173, 350):
        for address, script in published(bip):
            row = dict(network="bitcoin" if address.startswith("bc1") else "signet",
                       script=script, payee=current[script], source=f"BIP{bip}")
            if address != current[script]:
                row["superseded"] = address
            yield row
