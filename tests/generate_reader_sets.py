"""Generate public artifact cases independently of the reader."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, utils
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat


ROOT = Path(__file__).resolve().parents[1]
NETWORK = {"bitcoin": 1, "signet": 2, "regtest": 3}
VERSION = {"bitcoin": 0x0488B21E, "signet": 0x043587CF, "regtest": 0x043587CF}
BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
LOCK = 4224679
REVISION = 5
INPUT_CHARSET = ("0123456789()[],'/*abcdefgh@:$%{}IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~"
                 "ijklmnopqrstuvwxyzABCDEFGH`#\"\\ ")
CHECKSUM_CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
BAD_POINT = "02" + "ff" * 32
ZERO_HASH = "00" * 32
ACCEPTED = "accepted"
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ENDORSEMENT_TAG = hashlib.sha256(b"btc-policy/channel-endorsement/v0").digest()
LARGER_VAULTS = (
    ("vault-3-of-5-bitcoin", "bitcoin", 3, 5),
    ("vault-3-of-5-signet", "signet", 3, 5),
    ("vault-3-of-5-regtest", "regtest", 3, 5),
    ("vault-8-of-15-regtest", "regtest", 8, 15),
)


def tagged_hash(tag, message):
    tag_hash = hashlib.sha256(tag.encode("ascii")).digest()
    return hashlib.sha256(tag_hash + tag_hash + message).digest()


def public_key(scalar):
    return ec.derive_private_key(scalar, ec.SECP256K1()).public_key().public_bytes(
        Encoding.X962, PublicFormat.CompressedPoint).hex()


def checksum(body):
    """BIP380 descriptor checksum."""
    symbols, groups = [], []
    for char in body:
        index = INPUT_CHARSET.index(char)
        symbols.append(index & 31)
        groups.append(index >> 5)
        if len(groups) == 3:
            symbols.append(groups[0] * 9 + groups[1] * 3 + groups[2])
            groups = []
    if groups:
        symbols.append(groups[0] if len(groups) == 1 else groups[0] * 3 + groups[1])
    state = 1
    generators = (0xF5DEE51989, 0xA9FDCA3312, 0x1BAB10E32D, 0x3706B1677A, 0x644D626FFD)
    for symbol in symbols + [0] * 8:
        top = state >> 35
        state = ((state & 0x7FFFFFFFF) << 5) ^ symbol
        for bit, generator in enumerate(generators):
            if (top >> bit) & 1:
                state ^= generator
    state ^= 1
    return "".join(CHECKSUM_CHARSET[(state >> (5 * (7 - i))) & 31] for i in range(8))


def strings(values):
    encoded = [value.encode("utf-8") for value in values]
    return struct.pack("<I", len(encoded)) + b"".join(struct.pack("<I", len(v)) + v for v in encoded)


def manifest_preimage(m):
    """MAN-2 at revision 5: no ladder field, the six timing values stay node-local."""
    return b"".join([
        bytes.fromhex(m["wallet_id"]), struct.pack("<I", REVISION),
        bytes.fromhex(m["coordinator_auth_pubkey"]),
        struct.pack("<QQQQ", m["max_msg_bytes"], m["hot_max_per_tx"], m["hot_max_per_window"],
                    m["hot_window_secs"]),
        strings(m["hot_allowlist"]), strings([m["escape_descriptor"]])[4:],
        struct.pack("<IQBBIQQ", m["max_derivation_index"], m["escape_feerate_floor"],
                    m["escape_coverage_pct"], NETWORK[m["network"]], m["policy_version"],
                    m["refresh_min_interval_secs"], m["refresh_max_feerate"]),
        struct.pack("<I", len(m["nodes"])),
        *(struct.pack("<H", node["node_id"]) + bytes.fromhex(node["signing_pubkey"] + node["channel_pubkey"])
          + strings(node["transport_endpoints"]) for node in m["nodes"]),
    ])


def endorsement_preimage(manifest, node):
    return b"".join([
        bytes.fromhex(manifest["wallet_id"]),
        bytes.fromhex(manifest["manifest_hash"]),
        node["node_id"].to_bytes(2, "little"),
        bytes.fromhex(node["channel_pubkey"]),
        REVISION.to_bytes(4, "little"),
        strings(node["transport_endpoints"]),
    ])


def sign(scalar, digest):
    key = ec.derive_private_key(scalar, ec.SECP256K1())
    signature = key.sign(digest, ec.ECDSA(utils.Prehashed(hashes.SHA256()),
                                        deterministic_signing=True))
    r, s = utils.decode_dss_signature(signature)
    return utils.encode_dss_signature(r, min(s, ORDER - s)).hex()


def base58check(payload):
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    binary = payload + checksum
    value = int.from_bytes(binary, "big")
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(BASE58[digit])
    zeroes = len(binary) - len(binary.lstrip(b"\0"))
    return "1" * zeroes + "".join(reversed(digits))


class Cases:
    def __init__(self, output):
        self.output = output
        self.cases = {}
        self.points = {i: public_key(i) for i in range(1, 61)}
        self.signing_scalars = {self.points[i]: i for i in range(2, 17)}

    def checksummed(self, body):
        return body + "#" + checksum(body)

    def extended(self, network, point=33, *, version=None, parent=b"\0" * 4, size=78):
        if version is None:
            version = VERSION[network]
        point_hex = self.points[point] if isinstance(point, int) else point
        payload = (version.to_bytes(4, "big") + b"\0" + parent + b"\0" * 4
                   + b"\x42" * 32 + bytes.fromhex(point_hex))
        return base58check(payload[:size])

    def normal(self, threshold, node_keys):
        return f"and_v(v:pk({self.points[1]}),{self.multi(threshold, node_keys)})"

    def recovery(self, *, lock=LOCK, threshold=2, keys=None, lock_op="older"):
        if keys is None:
            keys = [self.points[i] for i in (22, 23, 24)]
        return f"and_v(v:{lock_op}({lock}),{self.multi(threshold, keys)})"

    @staticmethod
    def multi(threshold, keys, name="multi"):
        return f"{name}({threshold},{','.join(keys)})"

    def vault(self, normal=None, recovery=None):
        if normal is None:
            normal = self.normal(2, self.good_node_keys())
        if recovery is None:
            recovery = self.recovery()
        return f"wsh(or_i({normal},{recovery}))"

    def good_node_keys(self, count=3):
        return sorted(self.points[i] for i in range(2, 2 + count))

    def strong(self, network, first=None):
        """An escape wallet that `MAN-51` admits: two of three keys behind fourteen days."""
        keys = [f"[{name}]{self.extended(network, point)}/2/*" for name, point in
                (("abad1dea/2", 34), ("abad1deb/2", 45), ("abad1dec/2", 46))]
        return self.checksummed(f"wsh(and_v(v:older(2016),{self.multi(2, [first or keys[0], *keys[1:]])}))")

    def manifest(self, network):
        destination = self.checksummed(f"wpkh([deadbeef/0']{self.extended(network)}/<0;1>/*)")
        escape = (self.strong(network) if network == "bitcoin" else
                  self.checksummed(f"sh(wpkh([abad1dea/2]{self.extended(network, 34)}/2/*))"))
        definite = self.checksummed(f"wpkh({self.points[35]})")
        return {
            "protocol_version": REVISION,
            "wallet_id": "",
            "vault_descriptor": "",
            "manifest_hash": "",
            "coordinator_auth_pubkey": self.points[25],
            "t": 2,
            "n": 3,
            "recovery_timelock": LOCK,
            "policy_version": 1,
            "max_msg_bytes": 1048576,
            "hot_max_per_tx": 0x11111111,
            "hot_max_per_window": 0x22222222,
            "hot_window_secs": 0x33333333,
            "hot_allowlist": sorted([destination, definite]),
            "escape_descriptor": escape,
            "max_derivation_index": 5,
            "escape_feerate_floor": 1,
            "escape_coverage_pct": 95,
            "network": network,
            "refresh_min_interval_secs": 2592000,
            "refresh_max_feerate": 100,
            "nodes": [
                {"node_id": i, "signing_pubkey": key, "channel_pubkey": self.points[26 + i],
                 "transport_endpoints": endpoints, "channel_endorsement": "unverified fixture"}
                for i, (key, endpoints) in enumerate(zip(self.good_node_keys(), [
                    ["127.0.0.1:19001", "127.0.0.1:19011"],
                    ["127.0.0.1:19002"],
                    ["127.0.0.1:65535"],
                ]))
            ],
        }

    @staticmethod
    def bind_hash(manifest):
        manifest["manifest_hash"] = tagged_hash("btc-policy/manifest/v0", manifest_preimage(manifest)).hex()

    def endorse(self, manifest):
        for node in manifest["nodes"]:
            scalar = self.signing_scalars.get(node["signing_pubkey"])
            if scalar is not None:
                preimage = endorsement_preimage(manifest, node)
                digest = hashlib.sha256(ENDORSEMENT_TAG * 2 + preimage).digest()
                node["channel_endorsement"] = sign(scalar, digest)

    def report(self, manifest):
        return {
            "wallet_id": manifest["wallet_id"],
            "manifest_hash": manifest["manifest_hash"],
            "vault_descriptor": manifest["vault_descriptor"],
            "template": {
                "user_key": self.points[1],
                "threshold": manifest["t"],
                "node_keys": [node["signing_pubkey"] for node in manifest["nodes"]],
                "recovery_timelock": manifest["recovery_timelock"],
                "recovery_keys": [self.points[i] for i in (22, 23, 24)],
            },
            "allowlist": [*manifest["hot_allowlist"], manifest["escape_descriptor"]],
            **{name: manifest[name] for name in (
                "escape_descriptor", "max_derivation_index", "hot_max_per_tx", "network",
                "escape_feerate_floor", "escape_coverage_pct",
                "max_msg_bytes", "policy_version", "refresh_min_interval_secs", "refresh_max_feerate",
                "coordinator_auth_pubkey",
            )},
            "pinned_endpoints": [node["transport_endpoints"] for node in manifest["nodes"]],
        }

    def case(self, name, expected, *, network="bitcoin", body=None, edit=None,
             bind=True, edit_files=None, force_ascii=False, endorsement_edit=None,
             node_index=None, sign_for_control=False):
        manifest = self.manifest(network)
        canonical = self.checksummed(self.vault() if body is None else body)
        manifest["vault_descriptor"] = canonical
        manifest["wallet_id"] = hashlib.sha256(canonical.encode()).hexdigest()
        if edit is not None:
            edit(manifest)
        if bind:
            self.bind_hash(manifest)
        if expected == ACCEPTED or endorsement_edit is not None or sign_for_control:
            self.endorse(manifest)
        if endorsement_edit is not None:
            endorsement_edit(manifest, manifest["nodes"][node_index])
        files = {
            "manifest.json": json.dumps(manifest, ensure_ascii=force_ascii, separators=(",", ":")) + "\n",
            "descriptor.txt": canonical + "\n",
            "wallet-id.txt": manifest["wallet_id"] + "\n",
            "manifest-hash.txt": manifest["manifest_hash"] + "\n",
            "coordinator-auth.pubkey": manifest["coordinator_auth_pubkey"] + "\n",
        }
        if edit_files is not None:
            edit_files(files)
        directory = self.output / name
        directory.mkdir()
        for filename, contents in files.items():
            path = directory / filename
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(contents if isinstance(contents, bytes) else contents.encode("utf-8"))
        assert name not in self.cases
        if expected == ACCEPTED:
            assert all(node["channel_endorsement"] != "unverified fixture"
                       for node in manifest["nodes"])
            self.cases[name] = {"report": self.report(manifest)}
        else:
            self.cases[name] = {"refusal": expected}
            if node_index is not None:
                self.cases[name]["node_index"] = node_index

    def json_edit(self, name, expected, transform):
        self.case(name, expected, edit_files=lambda files:
                  files.update({"manifest.json": transform(files["manifest.json"])}))

    def write_cases(self):
        (self.output / "cases.json").write_text(
            json.dumps(dict(sorted(self.cases.items())), indent=2) + "\n", encoding="utf-8"
        )


def revision_and_json(c):
    for version in (1, 2, 3):
        c.case(f"revision-{version}", f"revision:{version}-never-sealed", bind=False,
               edit=lambda m: m.update(protocol_version=version, nodes=False))
    c.case("revision-4", "revision:unsupported", sign_for_control=True,
           edit=lambda m: m.update(protocol_version=4, escape_bump_max_fee_pct=0))
    c.case("revision-newer-missing-siblings", "revision:unsupported", bind=False,
           edit=lambda m: m.update(protocol_version=6, max_msg_bytes="bad current type"),
           edit_files=lambda files: [files.pop(name) for name in tuple(files) if name != "manifest.json"])
    c.case("revision-newer", "revision:unsupported", bind=False,
           edit=lambda m: m.update(protocol_version=6, nodes=False))
    for name, version in (("string", "5"), ("fraction", 5.0), ("null", None),
                          ("boolean", True), ("array", [5]), ("object", {"version": 5})):
        c.case(f"revision-{name}", "revision:wrong-type", bind=False,
               edit=lambda m: m.update(protocol_version=version))
    c.case("revision-negative", "revision:unsupported", bind=False,
           edit=lambda m: m.update(protocol_version=-1))
    c.case("revision-missing", "revision:missing", bind=False,
           edit=lambda m: m.pop("protocol_version"))
    c.json_edit("revision-negative-zero", "revision:invalid-integer",
                lambda text: text.replace('"protocol_version":5', '"protocol_version":-0', 1))
    c.json_edit("revision-escaped", ACCEPTED,
                lambda text: text.replace('"protocol_version"', r'"protocol_\u0076ersion"', 1))
    c.json_edit("json-duplicate-revision", "json:duplicate-member",
                lambda text: text.replace('"protocol_version":5', '"protocol_version":5,"protocol_version":5', 1))
    c.json_edit("json-duplicate-member", "json:duplicate-member",
                lambda text: text.replace('"policy_version":1', r'"policy_version":1,"policy_\u0076ersion":1', 1))
    c.json_edit("json-nested-duplicate", "json:duplicate-member",
                lambda text: text.replace('"node_id":0', '"node_id":0,"node_id":0', 1))
    c.json_edit("revision-before-json-profile", "revision:2-never-sealed",
                lambda text: text.replace('"protocol_version":5', '"protocol_version":2', 1)
                .replace('"max_msg_bytes":1048576', '"max_msg_bytes":1.5', 1))
    c.json_edit("revision-before-surrogate-value", "revision:2-never-sealed",
                lambda text: text.replace('"protocol_version":5', '"protocol_version":2', 1)
                .replace("unverified fixture", r"\udead", 1))
    c.json_edit("revision-before-surrogate-member", "revision:2-never-sealed",
                lambda text: text.replace('"protocol_version":5', '"protocol_version":2', 1)
                .replace('"policy_version"', r'"\ud800"', 1))
    c.json_edit("json-trailing", "json:trailing-data", lambda text: text + "false")
    c.json_edit("json-depth", "json:depth",
                lambda text: '{"nested":' + "[" * 65 + "]" * 65 + ',"protocol_version":5}')
    for name, spelling, reason in (
        ("fraction", "1.0", "fraction"), ("exponent", "1E+0", "exponent"),
        ("negative-zero", "-0", "negative-zero"), ("leading-zero", "01", "syntax"),
        ("leading-plus", "+1", "syntax"), ("incomplete-exponent", "1e-", "syntax"),
        ("positive-overflow", "18446744073709551616", "unsafe-integer"),
        ("negative-overflow", "-18446744073709551616", "unsafe-integer"),
    ):
        c.json_edit(f"json-{name}", f"json:{reason}",
                    lambda text: text.replace('"policy_version":1', f'"policy_version":{spelling}', 1))
    for name, transform in (
        ("trailing-comma", lambda text: text.rstrip()[:-1] + ",}"),
        ("bare-name", lambda text: text.replace('"network":', "network:", 1)),
        ("bad-escape", lambda text: text.replace("unverified fixture", r"bad\q", 1)),
        ("unpaired-surrogate", lambda text: text.replace("unverified fixture", r"\ud800", 1)),
        ("control-character", lambda text: text.replace("unverified fixture", "test\tbytes", 1)),
    ):
        c.json_edit(f"json-{name}", "json:syntax", transform)
    c.case("schema-missing", "schema:missing-member:t", edit=lambda m: m.pop("t"))
    c.case("schema-unknown", "schema:unknown-member", edit=lambda m: m.update(unsealed=1))
    c.case("schema-type", "schema:wrong-type:network", bind=False, edit=lambda m: m.update(network=1))
    c.case("schema-node-object", "schema:expected-object", bind=False, edit=lambda m: m["nodes"].__setitem__(0, 1))
    c.case("schema-node-missing-endorsement", "schema:missing-member:channel_endorsement",
           edit=lambda m: m["nodes"][0].pop("channel_endorsement"))
    c.case("schema-node-endpoints-type", "schema:wrong-type:transport_endpoints", bind=False,
           edit=lambda m: m["nodes"][0].update(transport_endpoints=[1]))
    c.case("schema-vector-field-name", "schema:unknown-member", bind=False,
           edit=lambda m: m["nodes"][0].update(endpoints=m["nodes"][0].pop("transport_endpoints")))


def reading(c):
    c.case("file-missing", "artifact:descriptor.txt:missing",
           edit_files=lambda files: files.pop("descriptor.txt"))
    c.case("file-manifest-missing", "artifact:manifest.json:missing",
           edit_files=lambda files: files.pop("manifest.json"))
    c.case("file-directory", "artifact:descriptor.txt:not-regular",
           edit_files=lambda files: files.update({"descriptor.txt/marker": files.pop("descriptor.txt")}))
    c.case("file-invalid-utf8", "artifact:manifest.json:invalid-utf8",
           edit_files=lambda files: files.update({"manifest.json": b"\xff\n"}))
    c.case("file-oversized", "artifact:wallet-id.txt:oversized",
           edit_files=lambda files: files.update({"wallet-id.txt": "0" * 257 + "\n"}))
    c.case("file-inaccessible", "artifact:descriptor.txt:inaccessible",
           edit_files=lambda files: files.pop("descriptor.txt"))
    (c.output / "file-inaccessible/descriptor.txt").symlink_to("descriptor.txt")
    c.case("good-symlink", ACCEPTED, edit_files=lambda files: files.pop("descriptor.txt"))
    (c.output / "good-symlink/descriptor.txt").symlink_to("../good-bitcoin/descriptor.txt")


def descriptor_and_template(c):
    c.case("descriptor-mismatch", "descriptor-mismatch", sign_for_control=True,
           edit=lambda m: m.update(vault_descriptor=c.checksummed(f"wpkh({c.points[1]})")))
    c.case("descriptor-checksum", "descriptor:bad-checksum",
           edit_files=lambda files: files.update({"descriptor.txt": c.vault() + "#00000000\n"}))
    c.case("descriptor-repeated-checksum", "descriptor:repeated-separators",
           edit_files=lambda files: files.update({"descriptor.txt": c.checksummed(c.vault() + "#extra")}))
    c.case("descriptor-unsupported", "descriptor:unsupported", body="raw(51)")
    c.case("descriptor-indefinite", "descriptor:indefinite",
           body=c.vault(normal=c.normal(2, [c.extended("bitcoin") + "/0"] + c.good_node_keys()[:2])))
    c.case("descriptor-point", "descriptor:invalid-point",
           body=c.vault(normal=c.normal(2, [BAD_POINT] + c.good_node_keys()[:2])))
    c.case("descriptor-extended-key", "descriptor:invalid-extended-key",
           body=c.vault(normal=c.normal(2, ["xpub"] + c.good_node_keys()[:2])))
    keys = c.good_node_keys()
    cases = (
        ("not-wsh", f"wpkh({c.points[1]})"),
        ("not-miniscript", f"wsh({c.multi(2, keys, 'sortedmulti')})"),
        ("not-or-i", f"wsh(pk({c.points[1]}))"),
        ("normal-branch", c.vault(normal=c.recovery())),
        ("recovery-branch", c.vault(recovery=c.recovery(lock_op="after"))),
        ("height-lock", c.vault(recovery=c.recovery(lock=30375))),
        ("lock-too-large", c.vault(recovery=c.recovery(lock=0x410000))),
        ("recovery-multisig", c.vault(recovery=c.recovery(threshold=1))),
        ("key-not-compressed", c.vault(normal=c.normal(2, ["[01234567]" + keys[0], *keys[1:]]))),
        ("duplicate-key", c.vault(recovery=c.recovery(keys=[c.points[1], c.points[23], c.points[24]]))),
        ("threshold-too-small", c.vault(normal=c.normal(1, keys))),
        ("wrong-node-count", c.vault(normal=c.normal(2, keys[:2]))),
        ("too-many-nodes", c.vault(normal=c.normal(9, c.good_node_keys(17)))),
        ("unordered-nodes", c.vault(normal=c.normal(2, list(reversed(keys))))),
    )
    for reason, body in cases:
        c.case(f"template-{reason}", f"template:{reason}", body=body,
               sign_for_control=reason == "not-wsh")
    c.case("template-unranged-extended", "template:key-not-compressed",
           body=c.vault(normal=c.normal(2, [c.extended("bitcoin"), *keys[1:]])))
    c.case("template-lock-before-recovery-size", "template:height-lock",
           body=c.vault(recovery=c.recovery(lock=30375, threshold=1)))
    c.case("template-duplicates-before-shape", "template:duplicate-key",
           body=c.vault(normal=c.normal(1, keys),
                        recovery=c.recovery(keys=[c.points[1], c.points[23], c.points[24]])))


def wallet_network_and_nodes(c):
    c.case("wallet-sibling", "wallet-id-mismatch", sign_for_control=True,
           edit_files=lambda files: files.update({"wallet-id.txt": ZERO_HASH}))
    c.case("wallet-manifest", "wallet-id-mismatch", edit=lambda m: m.update(wallet_id=ZERO_HASH),
           edit_files=lambda files: files.update({"wallet-id.txt": hashlib.sha256(
               c.checksummed(c.vault()).encode()).hexdigest()}))
    for field, value in (("t", 3), ("n", 4), ("recovery_timelock", LOCK + 1)):
        c.case(f"claim-{field.replace('_', '-')}", "template-claims-mismatch",
               edit=lambda m: m.update({field: value}), sign_for_control=field == "t")
    c.case("claim-node-count", "template-claims-mismatch", edit=lambda m: m["nodes"].pop())
    c.case("network-unknown", "network:expected-bitcoin-signet-regtest", bind=False,
           edit=lambda m: m.update(network="testnet"))
    c.case("network-escape-flavor", "destination:escape:expected-xpub:got-tpub", sign_for_control=True,
           edit=lambda m: m.update(escape_descriptor=c.strong("signet")))
    wrong_hot = c.checksummed(f"wpkh({c.extended('bitcoin')})")
    c.case("network-hot-flavor", "destination:hot[0]:expected-tpub:got-xpub", network="signet",
           edit=lambda m: m.update(hot_allowlist=[wrong_hot]))
    for name, descriptor, error in (
        ("no-checksum", f"wpkh({c.points[40]})", "not-canonical"),
        ("noncanonical", c.checksummed(f"WPKH({c.points[40].upper()})"), "not-canonical"),
        ("bad-checksum", f"wpkh({c.points[40]})#00000000", "bad-checksum"),
        ("unsupported", c.checksummed("raw(51)"), "unsupported"),
        ("point", c.checksummed(f"wpkh({BAD_POINT})"), "invalid-point"),
        ("extended-point", c.checksummed(f"wpkh({c.extended('bitcoin', BAD_POINT)})"), "invalid-point"),
    ):
        c.case(f"destination-{name}", f"destination:escape:{error}",
               edit=lambda m: m.update(escape_descriptor=descriptor))
    xpub = c.extended("bitcoin")
    for name, key in (
        ("checksum", xpub[:-1] + ("1" if xpub[-1] != "1" else "2")),
        ("payload-size", c.extended("bitcoin", size=77)),
        ("private-version", c.extended("bitcoin", version=0x0488ADE4)),
        ("depth-zero-parent", c.extended("bitcoin", parent=b"\0\0\0\1")),
    ):
        c.case(f"destination-{name}", "destination:escape:invalid-extended-key",
               edit=lambda m: m.update(escape_descriptor=c.checksummed(f"wpkh({key})")))
    duplicate = c.checksummed(f"wpkh({xpub}/<0;00>/*)")
    second = c.extended("bitcoin", 34)
    mismatched = c.checksummed(f"wsh(sortedmulti(2,{xpub}/<0;1>/*,{second}/<0;1;2>/*))")
    for name, descriptor in (("duplicate-multipath", duplicate), ("mismatched-multipath", mismatched)):
        c.case(f"destination-{name}", "destination:escape:unsupported",
               edit=lambda m: m.update(escape_descriptor=descriptor))
    key = c.points[40]
    for name, left, right in (
        ("relative", "older(1)", "older(4194305)"),
        ("absolute", "after(1)", "after(500000000)"),
    ):
        descriptor = c.checksummed(f"wsh(and_v(v:{left},and_v(v:{right},pk({key}))))")
        c.case(f"destination-incompatible-{name}-locks", "destination:escape:unsupported",
               edit=lambda m: m.update(escape_descriptor=descriptor))
    for name, script in (
        ("lock-alternatives", f"and_v(v:pk({key}),or_i(older(1),older(4194305)))"),
        ("absolute-and-relative-locks", f"and_v(v:after(1),and_v(v:older(4194305),pk({key})))"),
    ):
        c.case(f"good-{name}", ACCEPTED,
               edit=lambda m: m.update(hot_allowlist=[c.checksummed(f"wsh({script})")]))
    # MAN-39: 32 expressions deep on the rendering, wrappers included. The deepest path here is
    # wsh, each or_i, and_v, v and pk.
    def nested(depth):
        script = f"and_v(v:pk({c.points[41]}),pk({key}))"
        for index in range(depth - 4):
            script = f"or_i(pk({c.points[42]}),{script})" if index % 2 else f"or_i({script},pk({c.points[42]}))"
        return c.checksummed(f"wsh({script})")

    c.case("good-nested-32", ACCEPTED, edit=lambda m: m.update(hot_allowlist=[nested(32)]))
    c.case("destination-nested-33", "destination:hot[0]:too-deep", sign_for_control=True,
           edit=lambda m: m.update(hot_allowlist=[nested(33)]))
    # MAN-26 and MAN-28: one key expression used twice is one cosigner. Two expressions under one
    # master fingerprint are refused, and so is a Hot key under a cosigner's own extended key.
    cosigner = f"[0badcafe]{c.extended('bitcoin', 36)}/*"
    repeated = f"[0badcafe]{c.extended('signet', 36)}/*"
    c.case("good-repeated-cosigner", ACCEPTED, network="signet", edit=lambda m: m.update(
        escape_descriptor=c.checksummed(f"wsh(or_i(and_v(v:pk({repeated}),older(1)),pk({repeated})))")))
    c.case("independence-shared-fingerprint", "independence:fingerprint", sign_for_control=True, edit=lambda m: m.update(
        escape_descriptor=c.checksummed(f"wsh(and_v(v:older(2016),multi(2,{cosigner},[0badcafe]{c.extended('bitcoin', 37)}/*)))")))
    c.case("independence-hot-key", "independence:key-intersection", edit=lambda m: m.update(
        escape_descriptor=c.checksummed(f"wpkh({cosigner})"),
        hot_allowlist=[c.checksummed(f"wpkh({c.extended('bitcoin', 36)}/7/*)")]))
    c.case("independence-unranged-cosigner", "independence:unranged-cosigner", sign_for_control=True,
           edit=lambda m: m.update(escape_descriptor=c.checksummed(
               f"wsh(and_v(v:older(2016),multi(2,{cosigner},{c.points[40]})))")))
    for name, alter in (
        ("order", lambda m: m["hot_allowlist"].reverse()),
        ("duplicate", lambda m: m["hot_allowlist"].insert(0, m["hot_allowlist"][0])),
        ("escape", lambda m: m["hot_allowlist"].append(m["escape_descriptor"])),
    ):
        c.case(f"allowlist-{name}", "allowlist-order", edit=alter)
    c.case("coordinator-invalid-point", "coordinator-point",
           edit_files=lambda files: files.update({"coordinator-auth.pubkey": BAD_POINT}))
    c.case("coordinator-mismatch", "coordinator-mismatch", sign_for_control=True,
           edit_files=lambda files: files.update({"coordinator-auth.pubkey": c.points[41]}))
    c.case("coordinator-uppercase", "coordinator-point", sign_for_control=True,
           edit_files=lambda files: files.update({"coordinator-auth.pubkey": c.points[25].upper()}))
    c.case("coordinator-recovery-key", "coordinator-role-collision", sign_for_control=True,
           edit=lambda m: m.update(coordinator_auth_pubkey=c.points[23]))
    c.case("node-id", "node-id:0", sign_for_control=True, edit=lambda m: m["nodes"][0].update(node_id=9))
    c.case("node-signing-key", "node-signing-key:0",
           edit=lambda m: m["nodes"][0].update(signing_pubkey=c.points[42]))
    c.case("node-channel-point", "node-channel-point:0",
           edit=lambda m: m["nodes"][0].update(channel_pubkey=BAD_POINT))
    c.case("node-channel-repeated", "channel-repeated:1", sign_for_control=True,
           edit=lambda m: m["nodes"][1].update(channel_pubkey=m["nodes"][0]["channel_pubkey"]))
    for name, endpoint in (
        ("ipv4-leading-zero", "127.00.0.1:0"), ("ipv4-octet-range", "256.0.0.1:1"),
        ("ipv4-count", "127.0.1:1"), ("port-leading-zero", "[::1]:01"),
        ("ipv4-octet-separator", "1_0.0.0.1:80"), ("port-separator", "[::1]:1_0"),
        ("port-range", "[::1]:65536"), ("ipv6-zone", "[fe80::1%2]:1"),
        ("ipv6-embedded-ipv4", "[::ffff:192.00.2.1]:1"),
        ("ipv6-double-compression", "[::1::2]:1"),
        ("ipv6-empty-compression", "[1:2:3:4:5:6:7:8::]:1"),
        ("ipv6-unbracketed", "::1:1"), ("ipv6-hex-width", "[::00001]:1"),
        ("ipv6-ipv4-not-last", "[192.0.2.1::]:1"), ("hostname", "localhost:1"),
    ):
        c.case(f"endpoint-{name}", "node-endpoint:0",
               edit=lambda m: m["nodes"][0].update(transport_endpoints=[endpoint]),
               sign_for_control=name == "ipv6-zone")
    # MAN-4's routable form: IP literals that are neither loopback nor unspecified, and host
    # names, each in its one canonical text. Every node pins a routable endpoint here, so a
    # refusal names the endpoint and not a mix with the loopback form.
    def routable(*endpoints):
        return lambda m: [node.update(transport_endpoints=pinned)
                          for node, pinned in zip(m["nodes"], endpoints, strict=True)]

    peers = (["10.25.0.2:19001"], ["[fd00::3]:19001"])
    # The gate plants a validator that admits each of these, so they are endorsed as sealed.
    planted = {"ipv6-loopback", "ipv6-mapped-loopback", "ipv6-uncompressed", "name-localhost", "name-uppercase",
               "name-hex-address", "name-dotted-hex-address"}
    for name, pinned in (
        ("ipv4", ["10.25.0.1:19001", "192.0.2.1:65535"]),
        ("ipv6", ["[fd00::1]:19001", "[2001:db8::2:1]:19001", "[fd00:0:0:1::1]:1", "[1:2:3:4:5:6:7:8]:1",
                  "[2001:db8:0:1:1:1:1:1]:1", "[::ffff:192.0.2.1]:19001", "[::2]:1", "[1::]:1"]),
        ("name", ["node0.vault.test:19001", "node-0:1", "0a.1b:65535", "a" * 63 + ".test:1",
                  ".".join(["a" * 49] * 5) + ".abc:1"]),
    ):
        c.case(f"endpoint-routable-{name}", ACCEPTED, edit=routable(pinned, *peers))
    for name, endpoint in (
        ("ipv4-loopback-net", "127.0.0.2:19001"), ("ipv4-unspecified", "0.0.0.0:19001"),
        ("ipv4-port-zero", "10.25.0.1:0"),
        ("ipv6-loopback", "[::1]:19001"), ("ipv6-unspecified", "[::]:19001"),
        ("ipv6-mapped-loopback", "[::ffff:127.0.0.1]:19001"), ("ipv6-mapped-loopback-net", "[::ffff:127.9.9.9]:19001"),
        ("ipv6-mapped-unspecified", "[::ffff:0.0.0.0]:19001"), ("ipv6-mapped-hex", "[::ffff:c000:201]:19001"),
        ("ipv6-uppercase", "[FD00::1]:19001"), ("ipv6-leading-zero", "[fd00::01]:19001"),
        ("ipv6-uncompressed", "[fd00:0:0:0:0:0:0:1]:19001"), ("ipv6-one-group-compressed", "[fd00::2:3:4:5:6:7]:19001"),
        ("ipv6-shorter-run", "[fd00::1:0:0:0:1]:19001"), ("ipv6-later-run", "[fd00:0:0:1::1:1]:19001"),
        ("ipv6-dotted-tail", "[fd00::192.0.2.1]:19001"), ("ipv6-port-zero", "[fd00::1]:0"),
        ("ipv6-no-port", "[fd00::1]"), ("ipv6-zone-name", "[fe80::1%eth0]:19001"),
        ("name-localhost", "localhost:19001"), ("name-under-localhost", "node0.localhost:19001"),
        ("name-uppercase", "Node0.vault.test:19001"), ("name-trailing-dot", "node0.vault.test.:19001"),
        ("name-numeric-lookalike", "1.2.3:19001"), ("name-numeric-label", "node0.vault.123:19001"),
        ("name-hex-address", "0x7f000001:19001"), ("name-dotted-hex-address", "127.0.0.0x1:19001"),
        ("name-leading-hyphen", "-node0.vault.test:19001"), ("name-trailing-hyphen", "node0-.vault.test:19001"),
        ("name-underscore", "node_0.vault.test:19001"), ("name-empty-label", "node0..test:19001"),
        ("name-long-label", "a" * 64 + ".test:19001"), ("name-long", ".".join(["a" * 50] * 5) + ":19001"),
        ("name-non-ascii", "n\u00f8de.vault.test:19001"), ("name-port-zero", "node0.vault.test:0"),
        ("name-no-port", "node0.vault.test"), ("name-empty", ":19001"),
    ):
        c.case(f"endpoint-routable-{name}", "node-endpoint:0", edit=routable([endpoint], *peers),
               sign_for_control=name in planted)
    c.case("endpoint-routable-mixed", "node-endpoint:1",
           edit=lambda m: m["nodes"][0].update(transport_endpoints=["node0.vault.test:19001"]))
    for name, pinned in (("ipv6", "[fd00::1]:19001"), ("name", "node0.vault.test:19001")):
        c.case(f"endpoint-routable-shared-{name}", "node-endpoint:1", edit=routable([pinned], [pinned], peers[1]))
    c.case("endpoint-routable-shared-ipv4-mapped", "node-endpoint:1",
           edit=routable(["192.0.2.1:19001"], ["[::ffff:192.0.2.1]:19001"], peers[1]), sign_for_control=True)


def hash_cases(c):
    c.case("hash-sibling", "manifest-hash-mismatch", sign_for_control=True,
           edit_files=lambda files: files.update({"manifest-hash.txt": ZERO_HASH}))
    c.case("hash-manifest", "manifest-hash-mismatch",
           edit_files=lambda files: files.update({"manifest.json":
               files["manifest.json"].replace(json.loads(files["manifest.json"])["manifest_hash"], ZERO_HASH)}))
    c.case("hash-endpoint-order", "manifest-hash-mismatch",
           edit_files=lambda files: files.update({"manifest.json": files["manifest.json"].replace(
               '"127.0.0.1:19001","127.0.0.1:19011"', '"127.0.0.1:19011","127.0.0.1:19001"')}))
    for name, field, value in (
        ("u32", "policy_version", 2**32), ("index", "max_derivation_index", 2**32),
        ("negative", "policy_version", -1),
    ):
        c.case(f"width-{name}", "manifest-widths", bind=False,
               edit=lambda m: m.update({field: value}))


def endorsements(c):
    def transform(change):
        def edit(_manifest, node):
            node["channel_endorsement"] = change(node["channel_endorsement"])
        return edit

    def change_scalars(signature, change):
        r, s = utils.decode_dss_signature(bytes.fromhex(signature))
        return utils.encode_dss_signature(*change(r, s)).hex()

    def wrongly_signed(manifest, node, *, wrong_key=False, single_tag=False):
        preimage = endorsement_preimage(manifest, node)
        digest = hashlib.sha256(ENDORSEMENT_TAG * (1 if single_tag else 2) + preimage).digest()
        scalar = 26 if wrong_key else c.signing_scalars[node["signing_pubkey"]]
        node["channel_endorsement"] = sign(scalar, digest)

    for index in range(len(c.good_node_keys())):
        c.case(f"endorsement-corrupt-{index}", "endorsement:verification", node_index=index,
               endorsement_edit=transform(lambda sig: change_scalars(sig, lambda r, s: (r ^ 1, s))))
    for name, reason, change in (
        ("high-s", "high-s", lambda sig: change_scalars(sig, lambda r, s: (r, ORDER - s))),
        ("lax-der", "der", lambda sig: sig[:2] + "81" + sig[2:]),
        ("trailing", "der", lambda sig: sig + "00"),
        ("oversized", "length", lambda sig: sig.ljust(146, "0")),
        ("uppercase", "hex-form", str.upper),
        ("odd", "length", lambda sig: sig[:-1]),
        ("invalid-scalar", "invalid-scalar", lambda sig: change_scalars(sig, lambda _r, s: (0, s))),
    ):
        c.case(f"endorsement-{name}", f"endorsement:{reason}", node_index=0,
               endorsement_edit=transform(change))
    c.case("endorsement-wrong-key", "endorsement:verification", node_index=0,
           endorsement_edit=lambda m, node: wrongly_signed(m, node, wrong_key=True))
    c.case("endorsement-wrong-digest", "endorsement:verification", node_index=0,
           endorsement_edit=lambda m, node: wrongly_signed(m, node, single_tag=True))


def larger_vaults(cases):
    for name, network, threshold, count in LARGER_VAULTS:
        keys = cases.good_node_keys(count)

        def edit(manifest):
            nodes = [
                {"node_id": i, "signing_pubkey": key, "channel_pubkey": cases.points[40 + i],
                 "transport_endpoints": [f"127.0.0.1:{18332 + i}"], "channel_endorsement": ""}
                for i, key in enumerate(keys)
            ]
            hot = cases.checksummed(f"wpkh({cases.points[35]})")
            cosigner = f"[0badcafe]{cases.extended(network, 36)}/*"
            escape = cases.strong(network, cosigner) if network == "bitcoin" else cases.checksummed(f"wpkh({cosigner})")
            manifest.update(t=threshold, n=count, nodes=nodes, hot_allowlist=[hot],
                            escape_descriptor=escape)

        cases.case(name, ACCEPTED, network=network, body=cases.vault(cases.normal(threshold, keys)),
                   edit=edit)


def generate(output):
    output.mkdir()
    c = Cases(output)
    c.case("good-bitcoin", ACCEPTED)
    c.case("good-signet", ACCEPTED, network="signet", force_ascii=True)
    c.case("good-regtest", ACCEPTED, network="regtest")
    # WIR-1: every sealed integer may reach 2^53 - 1 and none may pass it.
    sealed = ("max_msg_bytes", "hot_max_per_tx", "hot_max_per_window", "hot_window_secs", "refresh_min_interval_secs",
              "refresh_max_feerate", "escape_feerate_floor")
    c.case("good-wide", ACCEPTED, edit=lambda m: m.update(dict.fromkeys(sealed, 2**53 - 1)))
    for field in ("max_msg_bytes", "hot_window_secs"):
        c.case(f"integer-{field.replace('_', '-')}", "json:unsafe-integer", sign_for_control=True,
               edit=lambda m: m.update({field: 2**53}))
    for name, lock, expected in (("template-zero-lock", 0x400000, "template:zero-lock"),
                                 ("good-max-units", 0x40FFFF, ACCEPTED)):
        c.case(name, expected, body=c.vault(recovery=c.recovery(lock=lock)), sign_for_control=True,
               edit=lambda m: m.update(recovery_timelock=lock),
               edit_files=lambda files: files.update({"descriptor.txt": "\t\v\f\r" +
                   files["descriptor.txt"].split("#")[0] + "\n"}))
    upper = c.vault().upper().replace(f"OLDER({LOCK})", f"OLDER(00{LOCK})")
    c.case("good-normalized", ACCEPTED,
           edit_files=lambda files: files.update({"descriptor.txt": c.checksummed(upper)}))
    reading(c)
    revision_and_json(c)
    descriptor_and_template(c)
    wallet_network_and_nodes(c)
    hash_cases(c)
    endorsements(c)
    runpy.run_path(str(ROOT / "tests/destination_fixtures.py"))["vaults"](c, base58check)
    larger_vaults(c)
    c.write_cases()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    generate(parser.parse_args().output)
