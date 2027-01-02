"""Independent revision-5 manifest and recovery vectors, and the specification's published bytes.

The model here rebuilds every published revision-5 byte string from its published fields. The
verifier and the node then answer for the same bytes and digests."""

import base64
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent / "node"))
import ceremony as c

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
SCALARS = {c.public(i.to_bytes(32, "big")).hex(): i.to_bytes(32, "big") for i in range(1, 32)}
POINTS = list(SCALARS)
REVISION = 5
UNITS_ONE = 0x400001
NETWORKS = {"bitcoin": 1, "signet": 2, "regtest": 3}
PUBLISHED = json.loads((ROOT / "tests/vectors/protocol-vectors.json").read_text())
EXPECTED_HASH = "fb4a8d39d745e05964a409c8f38f45a623a59a6b7cc5de830630116717540b5b"


def vault(lock):
    nodes = ",".join(sorted(POINTS[1:4]))
    cold = ",".join(POINTS[4:7])
    return c.checksum(f"wsh(or_i(and_v(v:pk({POINTS[0]}),multi(2,{nodes})),"
                      f"and_v(v:older({lock}),multi(2,{cold}))))")


def framed(blob):
    return struct.pack("<I", len(blob)) + blob


def strings(items):
    return struct.pack("<I", len(items)) + b"".join(framed(x.encode()) for x in items)


def descriptor(index):
    point = bytes.fromhex(POINTS[index])
    key = c.base58check(bytes.fromhex("043587cf") + bytes(9) + bytes([index]) * 32 + point)
    return c.checksum(f"wpkh([{c.hash160(point)[:4].hex()}]{key}/<0;1>/*)")


def low_s_sign(scalar, digest):
    signature = c.key(scalar).sign(digest, c.ec.ECDSA(c.utils.Prehashed(c.hashes.SHA256()),
                                                   deterministic_signing=True))
    r, s = c.utils.decode_dss_signature(signature)
    return c.utils.encode_dss_signature(r, min(s, c.ORDER - s)).hex()


def manifest_preimage(m):
    pack = struct.pack
    return (
        bytes.fromhex(m["wallet_id"]) + pack("<I", REVISION) +
        bytes.fromhex(m["coordinator_auth_pubkey"]) +
        pack("<QQQQ", *(m[k] for k in ("max_msg_bytes", "hot_max_per_tx", "hot_max_per_window",
                                       "hot_window_secs"))) +
        strings(m["hot_allowlist"]) + framed(m["escape_descriptor"].encode()) +
        pack("<IQBBIQQ", m["max_derivation_index"], m["escape_feerate_floor"], m["escape_coverage_pct"],
             NETWORKS[m["network"]], m["policy_version"], m["refresh_min_interval_secs"], m["refresh_max_feerate"]) +
        pack("<I", m["n"]) +
        b"".join(pack("<H", n["node_id"]) + bytes.fromhex(n["signing_pubkey"] + n["channel_pubkey"]) +
                 strings(n["transport_endpoints"]) for n in m["nodes"])
    )


def seal(m):
    m["wallet_id"] = c.sha256(m["vault_descriptor"].encode()).hex()
    m["manifest_hash"] = c.tagged("btc-policy/manifest/v0", manifest_preimage(m)).hex()
    for node in m["nodes"]:
        node["channel_endorsement"] = low_s_sign(SCALARS[node["signing_pubkey"]],
                                                  c.endorsement_digest(m, node))


def artifacts(directory, m):
    directory.mkdir()
    for file, value in {
        "manifest.json": c.dump(m), "descriptor.txt": m["vault_descriptor"] + "\n",
        "wallet-id.txt": m["wallet_id"] + "\n", "manifest-hash.txt": m["manifest_hash"] + "\n",
        "coordinator-auth.pubkey": m["coordinator_auth_pubkey"] + "\n",
    }.items():
        (directory / file).write_text(value)


def verify(directory, expected=None):
    outcome = subprocess.run([BIN / "btc-policy-verify", "verify", directory], capture_output=True, text=True)
    if expected is None:
        c.insist(outcome.returncode == 0, "revision-5 verifier rejected " + outcome.stderr)
        return json.loads(outcome.stdout)
    c.insist(outcome.returncode == 1 and outcome.stderr.splitlines()[0] == expected,
             f"revision-5 manifest expected {expected}, got {outcome.stderr!r}")


ONE_KEY, NO_LOCK = "one key alone can spend from it", "it can be spent without a relative lock of fourteen days"
LOCKED = "wsh(and_v(v:older({}),multi(2,A,B,C)))"
# CNF-196: descriptors by the answers that are yes. `and_n(X,Y)` is how MAN-39 renders `andor(X,Y,0)`.
ESCAPE_WALLETS = {
    (ONE_KEY, NO_LOCK): ("wpkh(A)", "tr(A)", "tr(A,multi_a(2,B,C))", "wsh(sortedmulti(2,A,A,B))", "wsh(t:or_c(pk(A),v:pk(B)))"),
    (ONE_KEY,): ("wsh(and_v(v:older(2016),pk(A)))",
                 "wsh(or_i(and_v(v:older(2016),multi(2,A,B)),and_v(v:older(52560),pk(C))))",
                 f"wsh(and_v(v:older(2016),and_v(v:sha256({'5a' * 32}),pk(A))))", "wsh(and_v(v:older(2016),or_b(pk(A),s:pk(B))))"),
    (NO_LOCK,): ("wsh(sortedmulti(2,A,B,C))", "sh(wsh(sortedmulti(2,A,B,C)))", "wsh(and_v(v:after(2000000000),multi(2,A,B,C)))",
                 "wsh(or_i(and_v(v:older(2016),multi(2,A,B)),multi(2,C,D)))",
                 "wsh(or_i(multi(2,C,D),and_v(v:older(2016),multi(2,A,B))))",
                 "wsh(or_d(multi(2,A,B),and_v(v:older(2016),multi(2,C,D))))",
                 "wsh(andor(multi(2,A,B),older(2016),multi(2,C,D)))", "wsh(and_v(or_c(pk(A),v:older(2016)),multi(2,B,C)))",
                 "wsh(thresh(3,pk(A),s:pk(B),s:pk(C),sln:older(2016)))",
                 *(LOCKED.format(lock) for lock in (2015, 65536, 67551, 4196666))),
    (): (*(LOCKED.format(lock) for lock in (2016, 65535, 67552, 4196667)), "wsh(and_n(multi(2,A,B,C),older(2016)))",
         "wsh(and_v(v:older(2016),thresh(2,pk(A),s:pk(B),s:pk(C))))",
         "wsh(and_v(v:older(2016),t:or_c(multi(2,A,B),v:multi(2,C,D))))")}


def escape_refusal(answers):
    return "escape-wallet: mainnet refuses this escape wallet: " + ", and ".join(answers) if answers else None


def escape_wallets(root, m):
    """CNF-196, offline: mainnet names each answer that is yes, and signet takes every wallet."""
    for network in ("bitcoin", "signet"):
        keys = {name: c.destination([], 0, network != "bitcoin").expression for name in "ABCDE"}
        write = lambda text: c.checksum(re.sub(r"\b[A-E]\b", lambda name: keys[name[0]], text))
        for answers, texts in ESCAPE_WALLETS.items():
            for index, text in enumerate(texts):
                case = deepcopy(m) | {"network": network, "escape_descriptor": write(text), "hot_allowlist": [write("wpkh(E)")]}
                seal(case)
                folder = root / f"escape-{network}-{len(answers)}-{answers[:1] == (NO_LOCK,)}-{index}"
                artifacts(folder, case)
                try:
                    verify(folder, escape_refusal(answers) if network == "bitcoin" else None)
                except ValueError as error:
                    raise ValueError(f"CNF-196 {network} {text}: {error}") from None


class Extended:
    """An extended public key whose secret the test holds. `odd` states the opposite parity of its point."""

    def __init__(self, scalar, chain, odd=False):
        self.scalar, self.chain, self.odd = scalar, chain, odd

    def child(self, *steps):
        scalar, chain = self.scalar, self.chain
        for step in steps:
            scalar, chain = c.child(scalar, chain, step)
        return Extended(scalar, chain)

    def key(self, fingerprint, tail):
        point = c.public(self.scalar)
        point = bytes([point[0] ^ self.odd]) + point[1:]
        return f"[{fingerprint}]{c.base58check(bytes.fromhex('043587cf') + bytes(9) + self.chain + point)}/{tail}"


def cosigners(root, m):
    """CNF-78 and MAN-28: the third key of a 2-of-3 on a test network meets another key, or only looks like it."""
    a, b, x = (Extended(bytes([index]) * 32, bytes([index + 1]) * 32) for index in (0x31, 0x41, 0x51))
    last, cross, print_ = m["max_derivation_index"], "independence:key-intersection", "independence:fingerprint"
    hot = m["hot_allowlist"][0].split("]")[0][-8:]
    last_key = x.child(1, last)
    node = {POINTS[1]: c.public(last_key.scalar).hex()}
    SCALARS.update({c.public(key.scalar).hex(): key.scalar for key in (last_key, x.child(1, last + 1))})
    minus = (c.ORDER - int.from_bytes(last_key.scalar, "big")).to_bytes(32, "big")
    # Each row: what is done, the second and third keys, the roles that take another key, and the refusal.
    for what, second, third, roles, refusal in (
            ("three keys of their own", b.key("b" * 8, "*"), x.key("c" * 8, "<0;1>/*"), {}, None),
            ("one fingerprint", b.key("b" * 8, "*"), x.key("b" * 8, "*"), {}, print_),
            ("the Hot wallet's fingerprint", b.key("b" * 8, "*"), x.key(hot, "*"), {}, print_),
            ("one extended key", x.key("b" * 8, "*"), x.key("c" * 8, "*"), {}, cross),
            ("a key and its child", x.key("b" * 8, "1/*"), x.child(1).key("c" * 8, "*"), {}, cross),
            ("a key and its child on the second branch alone", x.key("b" * 8, "<0;1>/*"), x.child(1).key("c" * 8, "*"), {}, cross),
            ("the opposite parity", x.key("b" * 8, "*"), Extended(x.scalar, bytes(32), odd=True).key("c" * 8, "*"), {}, cross),
            ("another child's own range", x.key("b" * 8, "0/*"), x.child(1).key("c" * 8, "*"), {}, None),
            ("a node key at the last index of the second branch", b.key("b" * 8, "*"), x.key("c" * 8, "<0;1>/*"), node, cross),
            ("a node key one index later", b.key("b" * 8, "*"), x.child(1).key("c" * 8, "*"),
             {POINTS[1]: c.public(x.child(1, last + 1).scalar).hex()}, None),
            ("the user key's negation", b.key("b" * 8, "*"), x.key("c" * 8, "<0;1>/*"), {POINTS[0]: c.public(minus).hex()}, cross),
            ("a recovery key as an ancestor", b.key("b" * 8, "*"), x.key("c" * 8, "1/*"), {POINTS[5]: c.public(x.child(1).scalar).hex()}, cross),
            ("the coordinator key", b.key("b" * 8, "*"), x.key("c" * 8, "<0;1>/*"), {POINTS[7]: node[POINTS[1]]}, cross)):
        text = c.dump(m)
        for old, new in roles.items():
            text = text.replace(old, new)
        case = json.loads(text)
        body = case["vault_descriptor"].split("#")[0]
        nodes = sorted(row["signing_pubkey"] for row in case["nodes"])
        for row, key in zip(case["nodes"], nodes, strict=True):
            row["signing_pubkey"] = key
        body = re.sub(r"(multi\(2,)[^)]*(\)\),and_v)", lambda found: found[1] + ",".join(nodes) + found[2], body, count=1)
        case.update(vault_descriptor=c.checksum(body), escape_descriptor=c.checksum(
            f"wsh(sortedmulti(2,{a.key('a' * 8, '*')},{second},{third}))"))
        seal(case)
        folder = root / f"cosigners-{what.replace(' ', '-')}"
        artifacts(folder, case)
        try:
            verify(folder, refusal)
        except ValueError as error:
            raise ValueError(f"CNF-78 {what}: {error}") from None


def assembled(root, m):
    assembly = deepcopy(m)
    for node in assembly["nodes"]:
        del node["channel_endorsement"]
    (root / "assembly.json").write_text(c.dump(assembly))
    (root / "manifest-hash.txt").write_text(m["manifest_hash"] + "\n")


def published_manifest(root):
    """WIR-34's manifest vector: the published fields give the published preimage and digest, and
    the node's reader gives that digest. It is no vault for mainnet: its escape wallet is one key."""
    vector = PUBLISHED["descriptor_manifest"]
    *hot, escape = (group["canonical"] for group in vector["descriptors"])
    stated = vector["manifest"]
    m = {key: value for key, value in stated.items() if key not in ("network", "nodes")} | dict(
        network={code: name for name, code in NETWORKS.items()}[stated["network"]], t=2, n=3,
        recovery_timelock=int(stated["vault_descriptor"].split("older(")[1].split(")")[0]),
        escape_descriptor=escape, hot_allowlist=sorted(hot),
        nodes=[dict(node_id=n["node_id"], signing_pubkey=n["signing_pubkey"], channel_pubkey=n["channel_pubkey"],
                    transport_endpoints=n["endpoints"]) for n in stated["nodes"]])
    seal(m)
    c.insist(manifest_preimage(m).hex() == vector["preimage"] and m["wallet_id"] == stated["wallet_id"] and
             m["manifest_hash"] == vector["manifest_hash"], "published manifest vector does not reproduce")
    folder = root / "published"
    artifacts(folder, m)
    verify(folder, escape_refusal((ONE_KEY, NO_LOCK)))
    assembled(folder, m)
    configs(folder, m, {"valid": {}})
    return m


def published_locks(root, m):
    """CHN-4 over the template and locks WIR-34 publishes."""
    vector = PUBLISHED["recovery_locks"]
    # Bit 31 disables the lock and 0 is no lock, so neither is a definite descriptor.
    reasons = {0x400000: "template:zero-lock", 0x410001: "template:lock-too-large", 1: "template:height-lock",
               30375: "template:height-lock", 0x80400001: "descriptor:unsupported", 0: "descriptor:unsupported"}
    c.insist(set(reasons) == set(vector["refused"]) and vector["accepted"], "the published refused locks changed")
    strong = re.sub(r"\b[ABC]\b", lambda _: c.destination([], 0, False).expression, LOCKED.format(2016))
    for lock in vector["accepted"] + vector["refused"]:
        case = deepcopy(m) | {"escape_descriptor": c.checksum(strong)}
        case.update(vault_descriptor=c.checksum(vector["template"].replace("{lock}", str(lock))), recovery_timelock=lock)
        seal(case)
        folder = root / f"published-lock-{lock}"
        artifacts(folder, case)
        verify(folder, reasons.get(lock))


def manifest_cases(root):
    m = dict(protocol_version=5, vault_descriptor=vault(UNITS_ONE), coordinator_auth_pubkey=POINTS[7],
             network="regtest", t=2, n=3, recovery_timelock=UNITS_ONE, max_msg_bytes=1048576,
             hot_max_per_tx=100000, hot_max_per_window=200000, hot_window_secs=600,
             max_derivation_index=2, escape_feerate_floor=1, escape_coverage_pct=51,
             policy_version=2, refresh_min_interval_secs=60, refresh_max_feerate=100,
             escape_descriptor=descriptor(20), hot_allowlist=[descriptor(21)],
             nodes=[dict(node_id=i, signing_pubkey=key, channel_pubkey=POINTS[12+i],
                         transport_endpoints=[f"127.0.0.1:{19001+i}"])
                    for i, key in enumerate(sorted(POINTS[1:4]))])
    seal(m)
    c.insist(m["manifest_hash"] == EXPECTED_HASH, "independent manifest hash vector drift")
    artifacts(root / "valid", m)
    report = verify(root / "valid")
    c.insist(report["manifest_hash"] == EXPECTED_HASH and report["template"]["recovery_timelock"] == UNITS_ONE,
             "valid revision-5 report differs")
    assembled(root, m)
    for i, (code, edit) in enumerate([
        ("revision:unsupported", lambda x: x.update(protocol_version=6)),
        ("schema:unknown-member", lambda x: x.update(escape_bump_max_fee_pct=0)),
        ("schema:missing-member:max_msg_bytes", lambda x: x.pop("max_msg_bytes")),
        ("descriptor:bad-checksum", lambda x: x.update(vault_descriptor=x["vault_descriptor"][:-8] + "00000000")),
        ("wallet-id-mismatch", lambda x: x.update(wallet_id="00" * 32)),
        ("template-claims-mismatch", lambda x: x.update(recovery_timelock=UNITS_ONE+1)),
        ("network:expected-bitcoin-signet-regtest", lambda x: x.update(network="testnet")),
        ("destination:escape:invalid-point", lambda x: x.update(escape_descriptor=c.checksum(
            "wpkh(02" + "ff" * 32 + ")"))),
        ("allowlist-order", lambda x: x["hot_allowlist"].append(x["escape_descriptor"])),
        ("independence:unranged-cosigner", lambda x: x.update(escape_descriptor=c.checksum(
            f"wpkh({POINTS[20]})"))),
        ("coordinator-point", lambda x: x.update(coordinator_auth_pubkey="02" + "ff"*32)),
        # The user key, a node key and a recovery key.
        *(("coordinator-role-collision", lambda x, key=key: x.update(coordinator_auth_pubkey=key))
          for key in (POINTS[0], POINTS[1], POINTS[4])),
        ("node-id:0", lambda x: x["nodes"][0].update(node_id=2)),
        ("node-signing-key:0", lambda x: x["nodes"][0].update(signing_pubkey=POINTS[10])),
        ("node-endpoint:0", lambda x: x["nodes"][0].update(transport_endpoints=["127.0.0.1:0"])),
        ("node-endpoint:1", lambda x: x["nodes"][1].update(
            transport_endpoints=x["nodes"][0]["transport_endpoints"])),
        # An IPv6 loopback literal, a local host name, and one routable host beside loopback ones.
        ("node-endpoint:0", lambda x: x["nodes"][0].update(transport_endpoints=["[::1]:19001"])),
        ("node-endpoint:0", lambda x: x["nodes"][0].update(transport_endpoints=["localhost:19001"])),
        ("node-endpoint:1", lambda x: x["nodes"][0].update(transport_endpoints=["node0.vault.test:19001"])),
        ("node-channel-point:0", lambda x: x["nodes"][0].update(channel_pubkey="02" + "ff"*32)),
        ("channel-coordinator:0", lambda x: x["nodes"][0].update(channel_pubkey=POINTS[7])),
        ("policy-range:max_msg_bytes", lambda x: x.update(max_msg_bytes=510)),
        ("policy-range:hot_max_per_tx", lambda x: x.update(hot_max_per_tx=200001)),
        ("policy-range:hot_window_secs", lambda x: x.update(hot_window_secs=0)),
        ("manifest-widths", lambda x: x.update(max_derivation_index=2**32)),
        ("policy-range:escape_coverage_pct", lambda x: x.update(escape_coverage_pct=50)),
        ("policy-range:escape_feerate_floor", lambda x: x.update(escape_coverage_pct=100)),
        ("policy-range:refresh_min_interval_secs", lambda x: x.update(refresh_min_interval_secs=0)),
        ("policy-range:refresh_max_feerate", lambda x: x.update(refresh_max_feerate=0)),
        ("schema:missing-member:channel_endorsement", lambda x: x["nodes"][0].pop("channel_endorsement")),
        ("manifest-hash-mismatch", lambda x: x.update(max_msg_bytes=1048575)),
        ("endorsement:length:0", lambda x: x["nodes"][0].update(channel_endorsement="a")),
        ("endorsement:hex-form:0", lambda x: x["nodes"][0].update(channel_endorsement="AB")),
        ("endorsement:der:0", lambda x: x["nodes"][0].update(channel_endorsement="00")),
        ("endorsement:verification:0", lambda x: x["nodes"][0].update(
            channel_endorsement=x["nodes"][1]["channel_endorsement"])),
    ]):
        invalid = deepcopy(m)
        edit(invalid)
        folder = root / f"invalid-{i}"
        artifacts(folder, invalid)
        verify(folder, code)
    for filename, invalid_value, reason in (
        ("descriptor.txt", vault(UNITS_ONE + 1), "descriptor-mismatch"),
        ("coordinator-auth.pubkey", POINTS[8], "coordinator-mismatch"),
    ):
        folder = root / ("mismatched-" + filename)
        artifacts(folder, m)
        (folder / filename).write_text(invalid_value + "\n")
        verify(folder, reason)
    for lock, reason in [(0x400000, "template:zero-lock"), (0x410001, "template:lock-too-large"),
                         (1, "template:height-lock"), (0x40FFFF, None)]:
        case = deepcopy(m)
        case.update(vault_descriptor=vault(lock), recovery_timelock=lock)
        seal(case)
        folder = root / f"recovery-{lock}"
        artifacts(folder, case)
        verify(folder, reason)
    return m


def configs(root, m, variants):
    top = {k: m[k] for k in ("protocol_version", "network", "policy_version",
           "max_derivation_index", "escape_feerate_floor", "escape_coverage_pct", "hot_max_per_tx",
           "hot_max_per_window", "hot_window_secs", "refresh_min_interval_secs", "refresh_max_feerate",
           "escape_descriptor", "coordinator_auth_pubkey")}
    top.update(descriptor=m["vault_descriptor"], allowlist=m["hot_allowlist"] + [m["escape_descriptor"]],
               listen_port=int(m["nodes"][0]["transport_endpoints"][0].rpartition(":")[2]), hold_secs=120,
               max_commitment_age_secs=600, duress_delay_secs=1)
    channel = dict(node_id=0, expected_manifest_hash=m["manifest_hash"], max_msg_bytes=m["max_msg_bytes"])
    nodes = [{("endpoints" if k == "transport_endpoints" else k): v for k, v in node.items()}
             for node in m["nodes"]]
    for name, changed in variants.items():
        backend = dict(rpc_addr="127.0.0.1:18443", auth=base64.b64encode(b"fixture:fixture").decode())
        path = root / f"{name}.toml"
        path.write_text(c.config_text(top | changed, channel, nodes, backend))
        path.chmod(0o600)


def compact(value):
    text = json.dumps(value, separators=(",", ":"), ensure_ascii=False)
    return text.replace("\\t", "\\u0009").replace("\\n", "\\u000a").encode()


def wires(root):
    """WIR-34's request, partial and envelope vectors, each rebuilt from its published fields and
    then handed to the node as bytes."""
    vector, link = PUBLISHED["wire"], PUBLISHED["wire"]["envelope"]
    wallet, coordinator = bytes.fromhex(vector["wallet_id"]), vector["coordinator_auth_pubkey"]
    (root / "wallet.bin").write_bytes(wallet)
    (root / "coordinator.bin").write_bytes(bytes.fromhex(coordinator))
    (root / "manifest.bin").write_bytes(bytes.fromhex(link["manifest_hash"]))
    (root / "channel.bin").write_bytes(bytes.fromhex(link["channel_pubkey"]))
    padded = {}
    for row in vector["requests"]:
        kind, fields = row["kind"], row["fields"]
        blobs = [fields[key].encode() for key in ("spend", "escape", "pin", "refresh") if key in fields]
        preimage = (wallet + struct.pack("<IB", REVISION, 1 if kind == "spend" else 2) +
                    b"".join(framed(blob) for blob in [*blobs, fields["nonce"].encode()]) +
                    struct.pack("<QI", fields["expiry"], fields["policy_version"]))
        digest = c.tagged("btc-policy/coord-request/v0", preimage)
        raw = compact({kind: fields})
        shape = compact({kind: {k: "" if k in ("pin", "nonce", "coord_sig") else v for k, v in fields.items()}})
        padded[kind] = raw.ljust(len(shape) + (912 if kind == "spend" else 528), b" ")
        c.insist(raw == row["canonical"].encode() and digest.hex() == row["digest"] and
                 fields["coord_sig"] == low_s_sign(SCALARS[coordinator], digest) and
                 (len(shape), len(padded[kind])) == (row["unpadded_bytes"], row["padded_bytes"]),
                 f"published {kind} vector does not reproduce")
        swapped = {kind: dict(reversed(list(fields.items())))}
        for suffix, data in ((".json", raw), (".padded", padded[kind]), (".digest", digest),
                             (".short", padded[kind][:-1]), (".dirty-pad", padded[kind][:-1] + b"\t"),
                             (".reordered", json.dumps(swapped).encode()),
                             (".wrong-order", compact(swapped).ljust(len(padded[kind]), b" "))):
            (root / (kind + suffix)).write_bytes(data)
    for name, data in {
        "removed-rungs": b'{"spend":{"spend":"", "escape":"", "escape_bumps":[]}}',
        "removed-clawback": b'{"clawback":{"clawback":""}}',
        "duplicate": b'{"refresh":{"refresh":"","refresh":""}}',
        "unknown": b'{"refresh":{"refresh":"","unrecognized":0}}',
        "bad-base64": b'{"refresh":{"refresh":"AB=="}}',
    }.items():
        (root / (name + ".json")).write_bytes(data)
    # API-5: a pin or nonce of at most 64 bytes and a coord_sig of at most 144 characters decode,
    # each measured over the UTF-8 bytes of the decoded JSON string; one byte more is HTTP 400.
    def bounded(pin=b"", nonce=b"", sig=b""):
        return (b'{"spend":{"spend":"","escape":"","pin":"' + pin + b'","nonce":"' + nonce +
                b'","coord_sig":"' + sig + b'"}}')
    utf8 = "\u00e9".encode() * 32  # 32 two-byte characters: 64 bytes.
    escaped = b"\\u00e9" * 32  # The same string spelled with JSON escapes.
    for name, data in {
        "bound-pin": bounded(pin=b"p" * 64), "over-pin": bounded(pin=b"p" * 65),
        "bound-pin-utf8": bounded(pin=utf8), "over-pin-utf8": bounded(pin=utf8 + b"p"),
        "bound-pin-escaped": bounded(pin=escaped), "over-pin-escaped": bounded(pin=escaped + b"p"),
        "bound-nonce": bounded(nonce=b"n" * 64), "over-nonce": bounded(nonce=b"n" * 65),
        "bound-coord-sig": bounded(sig=b"3" * 144), "over-coord-sig": bounded(sig=b"3" * 145),
    }.items():
        (root / (name + ".json")).write_bytes(data)
    padded["partial"] = compact(vector["partial"]).ljust(562, b" ")
    (root / "partial.padded").write_bytes(padded["partial"])
    for case in link["cases"]:
        label = case["payload"]
        wire = envelope(vector, "partial" if label == "partial" else "request", padded[label])
        c.insist((len(wire), c.sha256(wire).hex()) == (case["wire_bytes"], case["wire_sha256"]) and
                 json.loads(wire)["channel_sig"] == case["channel_sig"],
                 f"published {label} envelope does not reproduce")
        (root / (label + ".envelope")).write_bytes(wire)
        (root / (label + ".envelope-short")).write_bytes(wire[:-1])
    wire = (root / "partial.envelope").read_bytes()
    (root / "envelope.version").write_bytes(wire.replace(b'"protocol_version":5', b'"protocol_version":4'))


def envelope(vector, kind, padded):
    encoded, link = base64.b64encode(padded), vector["envelope"]
    outer = dict(msg_type=kind, protocol_version=REVISION, wallet_id=vector["wallet_id"],
                 manifest_hash=link["manifest_hash"], sender_node_id=link["sender_node_id"],
                 recipient_node_id=link["recipient_node_id"], payload_b64=encoded.decode(),
                 nonce=link["nonce"], timestamp=link["timestamp"])
    preimage = (framed(kind.encode()) + struct.pack("<I", REVISION) +
                bytes.fromhex(vector["wallet_id"] + link["manifest_hash"])
                + struct.pack("<HH", link["sender_node_id"], link["recipient_node_id"]) + framed(encoded)
                + framed(bytes.fromhex(link["nonce"])) + struct.pack("<Q", link["timestamp"]))
    outer["channel_sig"] = low_s_sign(SCALARS[link["channel_pubkey"]], c.tagged("btc-policy/channel-envelope/v0", preimage))
    return compact(outer).ljust(511 + len(encoded), b" ")


if __name__ == "__main__":
    # Keep the offline fixtures separate from the source tree.
    os.umask(0o077)
    with TemporaryDirectory(prefix="revision-five-", dir=os.environ.get("TMPDIR") or ROOT / ".lake") as directory:
        root = Path(directory)
        m = manifest_cases(root)
        configs(root, m, {"valid": {}, "bad-local": {"hold_secs": 600}})
        published_locks(root, published_manifest(root))
        escape_wallets(root, m)
        cosigners(root, m)
        wires(root)
        subprocess.run([BIN / "node-test", "revision-five", root], check=True)
