"""Independent revision-5 manifest, recovery sequence and channel vectors."""

import base64
from copy import deepcopy
import json
import os
from pathlib import Path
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


def seal(m):
    pack = struct.pack
    m["wallet_id"] = c.sha256(m["vault_descriptor"].encode()).hex()
    preimage = (
        bytes.fromhex(m["wallet_id"]) + pack("<I", REVISION) +
        bytes.fromhex(m["coordinator_auth_pubkey"]) +
        pack("<QQQQ", *(m[k] for k in ("max_msg_bytes", "hot_max_per_tx", "hot_max_per_window",
                                       "hot_window_secs"))) +
        strings(m["hot_allowlist"]) + framed(m["escape_descriptor"].encode()) +
        pack("<IQBBIQQ", m["max_derivation_index"], m["escape_feerate_floor"], m["escape_coverage_pct"],
             3, m["policy_version"], m["refresh_min_interval_secs"], m["refresh_max_feerate"]) +
        pack("<I", m["n"]) +
        b"".join(pack("<H", n["node_id"]) + bytes.fromhex(n["signing_pubkey"] + n["channel_pubkey"]) +
                 strings(n["transport_endpoints"]) for n in m["nodes"])
    )
    m["manifest_hash"] = c.tagged("btc-policy/manifest/v0", preimage).hex()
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
    assembly = deepcopy(m)
    for node in assembly["nodes"]:
        del node["channel_endorsement"]
    (root / "assembly.json").write_text(c.dump(assembly))
    (root / "manifest-hash.txt").write_text(m["manifest_hash"] + "\n")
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
        ("coordinator-role-collision", lambda x: x.update(coordinator_auth_pubkey=POINTS[0])),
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


def configs(root, m):
    top = {k: m[k] for k in ("protocol_version", "network", "policy_version",
           "max_derivation_index", "escape_feerate_floor", "escape_coverage_pct", "hot_max_per_tx",
           "hot_max_per_window", "hot_window_secs", "refresh_min_interval_secs", "refresh_max_feerate",
           "escape_descriptor", "coordinator_auth_pubkey")}
    top.update(descriptor=m["vault_descriptor"], allowlist=m["hot_allowlist"] + [m["escape_descriptor"]],
               listen_port=19001, hold_secs=120, max_commitment_age_secs=600)
    channel = dict(node_id=0, expected_manifest_hash=m["manifest_hash"], max_msg_bytes=m["max_msg_bytes"],
                   max_concurrent_channel_requests=3)
    nodes = [{("endpoints" if k == "transport_endpoints" else k): v for k, v in node.items()}
             for node in m["nodes"]]
    for name, values in (("valid", top), ("bad-local", dict(top, hold_secs=600))):
        backend = dict(rpc_addr="127.0.0.1:18443", auth=base64.b64encode(b"fixture:fixture").decode())
        path = root / f"{name}.toml"
        path.write_text(c.config_text(values, channel, nodes, backend))
        path.chmod(0o600)


def compact(value):
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False).encode().replace(b"\\t", b"\\u0009")


def wires(root, m):
    wallet = bytes.fromhex(m["wallet_id"])
    (root / "wallet.bin").write_bytes(wallet)
    (root / "coordinator.bin").write_bytes(bytes.fromhex(m["coordinator_auth_pubkey"]))
    (root / "manifest.bin").write_bytes(bytes.fromhex(m["manifest_hash"]))
    for tag, kind in enumerate(("spend", "refresh"), 1):
        psbt = "cHNidP8="
        fields = {kind: psbt}
        if tag == 1:
            fields.update(escape=psbt, pin='π\t"\\')
        fields.update(nonce="é\t", expiry=2**64-1, policy_version=2, coord_sig="")
        prefix = wallet + struct.pack("<IB", REVISION, tag) + framed(psbt.encode())
        if tag == 1:
            prefix += framed(psbt.encode()) + framed(fields["pin"].encode())
        preimage = prefix + framed(fields["nonce"].encode()) + struct.pack("<QI", fields["expiry"], 2)
        digest = c.tagged("btc-policy/coord-request/v0", preimage)
        shape = compact({kind: dict(fields, **{f: "" for f in fields if f in ("pin", "nonce", "coord_sig")})})
        fields["coord_sig"] = low_s_sign(SCALARS[m["coordinator_auth_pubkey"]], digest)
        raw = compact({kind: fields})
        padded = raw.ljust(len(shape) + (912 if tag == 1 else 528), b" ")
        for suffix, data in ((".json", raw), (".padded", padded), (".digest", digest), (".short", padded[:-1]),
                             (".dirty-pad", padded[:-1]+b"\t"),
                             (".reordered", json.dumps({kind: dict(reversed(list(fields.items())))}).encode()),
                             (".wrong-order", compact({kind: dict(reversed(list(fields.items())))}).ljust(len(padded), b" "))):
            (root / (kind + suffix)).write_bytes(data)
    for name, data in {
        "removed-rungs": b'{"spend":{"spend":"", "escape":"", "escape_bumps":[]}}',
        "removed-clawback": b'{"clawback":{"clawback":""}}',
        "duplicate": b'{"refresh":{"refresh":"","refresh":""}}',
        "unknown": b'{"refresh":{"refresh":"","unrecognized":0}}',
        "bad-base64": b'{"refresh":{"refresh":"AB=="}}',
    }.items():
        (root / (name + ".json")).write_bytes(data)
    signer = m["nodes"][0]["channel_pubkey"]
    (root / "channel.bin").write_bytes(bytes.fromhex(signer))
    der = low_s_sign(SCALARS[signer], bytes([1]) * 32)
    partial = dict(commitment_id="11"*32, wallet_id=m["wallet_id"], txid="22"*32, input=0,
                   signer_node_id=0, sighash_type=1, spend_purpose="escape", user_sig_hash="33"*32,
                   partial_sig=der)
    payload = compact(partial).ljust(562, b" ")
    (root / "partial.padded").write_bytes(payload)
    for label, kind, padded in (
        ("partial", "partial", payload),
        ("spend", "request", (root / "spend.padded").read_bytes()),
        ("refresh", "request", (root / "refresh.padded").read_bytes()),
    ):
        wire = envelope(m, signer, kind, padded)
        (root / (label + ".envelope")).write_bytes(wire)
        (root / (label + ".envelope-short")).write_bytes(wire[:-1])
    wire = (root / "partial.envelope").read_bytes()
    c.insist(len(wire) == 1263, "revision-5 Partial envelope vector width")
    (root / "envelope.version").write_bytes(wire.replace(b'"protocol_version":5', b'"protocol_version":4'))


def envelope(m, signer, kind, padded):
    encoded = base64.b64encode(padded)
    stamp = 2**64-1
    outer = dict(msg_type=kind, protocol_version=REVISION, wallet_id=m["wallet_id"],
                 manifest_hash=m["manifest_hash"], sender_node_id=0, recipient_node_id=1,
                 payload_b64=encoded.decode(), nonce="44"*16, timestamp=stamp)
    preimage = (framed(kind.encode()) + struct.pack("<I", REVISION) +
                bytes.fromhex(m["wallet_id"] + m["manifest_hash"])
                + struct.pack("<HH", 0, 1) + framed(encoded) + framed(bytes.fromhex(outer["nonce"]))
                + struct.pack("<Q", stamp))
    outer["channel_sig"] = low_s_sign(SCALARS[signer], c.tagged("btc-policy/channel-envelope/v0", preimage))
    return compact(outer).ljust(511 + len(encoded), b" ")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="revision-five-", dir=os.environ.get("TMPDIR") or ROOT / ".lake") as directory:
        root = Path(directory)
        m = manifest_cases(root)
        configs(root, m)
        wires(root, m)
        subprocess.run([BIN / "node-test", "revision-five", root], check=True)
