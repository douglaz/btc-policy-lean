#!/usr/bin/env python3
"""Create and exercise a test-only regtest vault on a user-owned RAM disk."""

import argparse
import base64
from contextlib import contextmanager, ExitStack
from dataclasses import dataclass, field
import errno
import hashlib
import hmac
import json
import os
from pathlib import Path
import pty
import re
import secrets
import select
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import termios
from time import monotonic, sleep

from argon2.low_level import Type, hash_secret, hash_secret_raw
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils


ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
# PIN slot Argon2id costs as (passes, KiB, lanes, version). A real configuration gives both
# slots RFC 9106's second recommended option, so the costs say nothing about a slot. The weak
# fixture costs differ per PIN on purpose: a node that hashed only the matching slot would show
# it in its latency. That makes them a tell, for throwaway test vaults only.
PIN_COST = (3, 65536, 4, 19)
WEAK_PIN_COSTS = [(1, 32, 1, 16), (2, 48, 2, 19)]
# What a guardian run with --allow-weak-kdf enrolls on both of its slots.
GUARDIAN_WEAK_PIN_COST = (1, 32, 1, 19)
PIN_VERIFIER_TAG = "btc-policy/pin-verifier/v0"
PIN_ROLE_TAG = "btc-policy/pin-role/v0"
RECOVERY_LOCK = 4224679
THRESHOLD = 3
FIXTURES = {
    "max_derivation_index": 8,
    "hold_secs": 120,
    "hot_max_per_tx": 50000000,
    "hot_max_per_window": 100000000,
    "hot_window_secs": 172800,
    "max_commitment_age_secs": 600,
    "duress_delay_secs": 1,
    "refresh_min_interval_secs": 2592000,
    "refresh_max_feerate": 100,
    "escape_coverage_pct": 95,
    "escape_feerate_floor": 1,
    "protocol_version": 5,
    "policy_version": 1,
    "network": "regtest",
}
MAX_MSG_BYTES = 1048576
ATTEMPT_BUDGET = {
    "max_attempts": 5, "window_secs": 3600, "backoff_schedule": [0], "lockout_secs": 900,
}
BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
CHECKSUM_INPUT = (
    "0123456789()[],'/*abcdefgh@:$%{}IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~"
    "ijklmnopqrstuvwxyzABCDEFGH`#\"\\ "
)
CHECKSUM_OUTPUT = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"


def insist(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha256(data):
    return hashlib.sha256(data).digest()


def hash160(value):
    return hashlib.new("ripemd160", sha256(value)).digest()


def tagged(tag, data):
    tag_hash = sha256(tag.encode("ascii"))
    return sha256(tag_hash + tag_hash + data)


def key(scalar):
    number = int.from_bytes(scalar, "big")
    insist(0 < number < ORDER, "scalar outside the secp256k1 range")
    return ec.derive_private_key(number, ec.SECP256K1())


def public(scalar):
    return key(scalar).public_key().public_bytes(
        serialization.Encoding.X962, serialization.PublicFormat.CompressedPoint
    )


def secret(inventory, size=32):
    data = secrets.token_bytes(size)
    inventory.append(data)
    return data


def channel_scalar(scalar):
    for suffix in [b""] + [bytes([counter]) for counter in range(256)]:
        derived = tagged("btc-policy/channel-key/v0", scalar + suffix)
        if 0 < int.from_bytes(derived, "big") < ORDER:
            return derived
    raise ValueError("channel key counter exhausted")


GUARDIAN_CHAIN = sha256(b"btc-policy/guardian-chain-code/v0")


def child(scalar, chain, index):
    """BIP-32's private parent key to private child key, unhardened: the child and its chain code."""
    digest = hmac.digest(chain, public(scalar) + index.to_bytes(4, "big"), "sha512")
    tweak = int.from_bytes(digest[:32], "big")
    number = (tweak + int.from_bytes(scalar, "big")) % ORDER
    insist(tweak < ORDER and number, "invalid fixture child derivation")
    return number.to_bytes(32, "big"), digest[32:]


def guardian_steps(parent):
    """MAN-16: the first step's child of a guardian's parent secret, and its signing key."""
    middle, chain = child(parent, GUARDIAN_CHAIN, 0)
    return middle, child(middle, chain, 0)[0]


def checksum(body):
    generators = [0xF5DEE51989, 0xA9FDCA3312, 0x1BAB10E32D, 0x3706B1677A, 0x644D626FFD]
    symbols = []
    classes = 0
    for index, char in enumerate(body):
        position = CHECKSUM_INPUT.index(char)
        symbols.append(position & 31)
        classes = 3 * classes + (position >> 5)
        if index % 3 == 2:
            symbols.append(classes)
            classes = 0
    if len(body) % 3:
        symbols.append(classes)
    state = 1
    for symbol in symbols + [0] * 8:
        top, state = state >> 35, ((state & 0x7FFFFFFFF) << 5) ^ symbol
        for i, generator in enumerate(generators):
            if top & (1 << i):
                state ^= generator
    state ^= 1
    return body + "#" + "".join(CHECKSUM_OUTPUT[state >> (5 * i) & 31] for i in range(7, -1, -1))


def base58check(payload):
    message = payload + sha256(sha256(payload))[:4]
    number = int.from_bytes(message, "big")
    encoded = ""
    while number:
        number, digit = divmod(number, 58)
        encoded = BASE58[digit] + encoded
    return "1" * (len(message) - len(message.lstrip(b"\0"))) + encoded


@dataclass
class Destination:
    descriptor: str
    fingerprint: str
    expression: str
    points: list
    scalars: list = field(default_factory=list, repr=False)


def destination(inventory, max_index, testnet=True):
    seed = secret(inventory)
    master = hmac.digest(b"Bitcoin seed", seed, "sha512")
    scalar, chain = master[:32], master[32:]
    inventory.append(scalar)
    point = public(scalar)
    fingerprint = hash160(point)[:4].hex()
    version = 0x043587CF if testnet else 0x0488B21E
    payload = struct.pack(">I", version) + bytes(9) + chain + point
    expression = f"[{fingerprint}]{base58check(payload)}/*"
    points, scalars = [point], [scalar]
    for index in range(max_index + 1):
        derived = child(scalar, chain, index)[0]
        inventory.append(derived)
        points.append(public(derived))
        scalars.append(derived)
    return Destination(checksum(f"wpkh({expression})"), fingerprint, expression, points, scalars)


def variable(data):
    return struct.pack("<I", len(data)) + data


def endpoint_bytes(endpoints):
    return struct.pack("<I", len(endpoints)) + b"".join(variable(e.encode()) for e in endpoints)


def manifest_hash(manifest):
    m = manifest
    allow = sorted(set(m["hot_allowlist"]) - {m["escape_descriptor"]})
    fields = [
        bytes.fromhex(m["wallet_id"]), struct.pack("<I", m["protocol_version"]),
        bytes.fromhex(m["coordinator_auth_pubkey"]), struct.pack("<QQQQ", m["max_msg_bytes"],
            m["hot_max_per_tx"], m["hot_max_per_window"], m["hot_window_secs"]),
        struct.pack("<I", len(allow)), *(variable(desc.encode()) for desc in allow),
        variable(m["escape_descriptor"].encode()), struct.pack("<IQBBIQQ", m["max_derivation_index"],
            m["escape_feerate_floor"], m["escape_coverage_pct"],
            {"bitcoin": 1, "signet": 2, "regtest": 3}[m["network"]], m["policy_version"],
            m["refresh_min_interval_secs"], m["refresh_max_feerate"]),
        struct.pack("<I", len(m["nodes"])),
    ]
    for node in sorted(m["nodes"], key=lambda entry: entry["node_id"]):
        fields.extend((struct.pack("<H", node["node_id"]), bytes.fromhex(node["signing_pubkey"]),
                       bytes.fromhex(node["channel_pubkey"]), endpoint_bytes(node["transport_endpoints"])))
    return tagged("btc-policy/manifest/v0", b"".join(fields)).hex()


def endorsement_digest(manifest, node):
    preimage = (bytes.fromhex(manifest["wallet_id"] + manifest["manifest_hash"])
                + struct.pack("<H", node["node_id"]) + bytes.fromhex(node["channel_pubkey"])
                + struct.pack("<I", manifest["protocol_version"])
                + endpoint_bytes(node["transport_endpoints"]))
    return tagged("btc-policy/channel-endorsement/v0", preimage)


def pin_slot(pin, role, cost, inventory):
    """One unlabelled slot. The Argon2id output is hashed twice and never stored."""
    passes, memory, lanes, version = cost
    salt = secrets.token_bytes(16)
    raw = hash_secret_raw(pin, salt, passes, memory, lanes, 32, Type.ID, version=version)
    inventory.append(raw)
    return {"params": f"$argon2id$v={version}$m={memory},t={passes},p={lanes}", "salt": salt.hex(),
            "verifier": tagged(PIN_VERIFIER_TAG, salt + raw).hex(),
            "role_mask": bytes([tagged(PIN_ROLE_TAG, salt + raw)[0] ^ role]).hex()}


def slot_reading(slot, pin):
    """What a node computes for `pin` on one slot: whether the verifier matches, and the unmasked role byte."""
    version, costs = slot["params"].split("$")[2:]
    memory, passes, lanes = (int(part[2:]) for part in costs.split(","))
    salt = bytes.fromhex(slot["salt"])
    raw = hash_secret_raw(pin, salt, passes, memory, lanes, 32, Type.ID, version=int(version[2:]))
    return (tagged(PIN_VERIFIER_TAG, salt + raw).hex() == slot["verifier"],
            tagged(PIN_ROLE_TAG, salt + raw)[0] ^ int(slot["role_mask"], 16))


def pin_slots(pins, costs, inventory):
    """One node's two slots for the Normal PIN (role 0) and the Duress PIN (role 1): fresh salts,
    and an order drawn from the system CSPRNG for this node alone."""
    slots = [pin_slot(pin, role, cost, inventory) for role, (pin, cost) in enumerate(zip(pins, costs, strict=True))]
    insist(slots[0]["salt"] != slots[1]["salt"], "equal PIN slot salts")
    secrets.SystemRandom().shuffle(slots)
    for role, pin in enumerate(pins):
        held = [unmasked for matched, unmasked in (slot_reading(slot, pin) for slot in slots) if matched]
        insist(held == [role], "PIN slots do not hold the two distinct roles")
    return slots


def slot_case(slot):
    """A slot as the configuration suite hands it to the parser beside the file."""
    version, costs = slot["params"].split("$")[2:]
    memory, passes, lanes = (int(part[2:]) for part in costs.split(","))
    return {"version": int(version[2:]), "passes": passes, "memory": memory, "lanes": lanes,
            "salt": slot["salt"], "verifier": slot["verifier"], "roleMask": int(slot["role_mask"], 16)}


def sign_endorsement(manifest, node, scalar):
    # Deterministic, so that one input always gives one sealed set.
    sig = key(scalar).sign(endorsement_digest(manifest, node),
                           ec.ECDSA(utils.Prehashed(hashes.SHA256()), deterministic_signing=True))
    r, s = utils.decode_dss_signature(sig)
    return utils.encode_dss_signature(r, min(s, ORDER - s)).hex()


def verify_endorsement(manifest, node):
    point = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256K1(), bytes.fromhex(node["signing_pubkey"]))
    point.verify(bytes.fromhex(node["channel_endorsement"]), endorsement_digest(manifest, node),
                 ec.ECDSA(utils.Prehashed(hashes.SHA256())))


def write_private(path, value):
    fd, temporary = tempfile.mkstemp(prefix=".private-", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as output:
            output.write(value)
            output.flush()
            os.fsync(output.fileno())
        os.replace(temporary, path)
    finally:
        Path(temporary).unlink(missing_ok=True)


def dump(value):
    return json.dumps(value, indent=2) + "\n"


def assignments(items):
    return "".join(f"{name} = {json.dumps(value)}\n" for name, value in items.items())


def names_pin_role(text):
    # The writer emits bare assignment keys and table names at the start of a line.
    names = re.findall(r"^[ \t]*(?:\[\[?)?([a-z0-9_.-]+)[ \t]*(?==|\])", text, re.I | re.M)
    return any(re.search("normal|duress", name, re.I) for name in names if name != "duress_delay_secs")


TOP_KEYS = """protocol_version network policy_version descriptor escape_descriptor allowlist
coordinator_auth_pubkey max_derivation_index hot_max_per_tx hot_max_per_window hot_window_secs
refresh_min_interval_secs refresh_max_feerate escape_coverage_pct escape_feerate_floor hold_secs
max_commitment_age_secs combine_slack_secs duress_delay_secs epsilon_secs delivery_horizon_secs read_auth""".split()


def config_text(top, channel, nodes, backend=None, budget=ATTEMPT_BUDGET, operator=None):
    """Reference WIR-15 encoder. Host values in the test's metadata are never rendered."""
    def ordered(values, keys):
        return assignments({key: values[key] for key in keys if key in values} |
                           {key: value for key, value in values.items() if key not in keys})

    values = {name: value for name, value in top.items() if name not in ("pin_slots", "listen_port", "listen_addr")}
    text = "# btc-policy vault configuration. It holds no secret.\n" + ordered(values, TOP_KEYS)
    for slot in top.get("pin_slots", ()):
        text += "\n[[pin_slots]]\n" + assignments(slot)
    if budget is not None:
        text += "\n[pin_attempt_budget]\n" + ordered(budget, ATTEMPT_BUDGET)
    if operator is not None:
        text += "\n[escape_operator]\n" + ordered(operator, ("recipient", "endpoint", "tls_pubkey_hex"))
    if channel is not None:
        stated = {key: value for key, value in channel.items() if key != "node_id"}
        text += "\n[channel]\n" + ordered(stated, ("expected_manifest_hash", "max_msg_bytes"))
        for node in nodes:
            text += "\n[[channel.nodes]]\n" + ordered(node,
                ("node_id", "signing_pubkey", "channel_pubkey", "channel_endorsement", "endpoints"))
    return text


def validate_policy(m, escape, hot):
    age = FIXTURES["max_commitment_age_secs"]
    cover = m["escape_coverage_pct"]
    insist(120 < age <= m["hot_window_secs"] and 120 + 60 <= age and 0 < 60 < age,
           "invalid fixture hold, expiry, slack or delivery horizon")
    insist(0 < m["hot_max_per_tx"] <= m["hot_max_per_window"], "invalid fixture hot budget")
    insist(m["refresh_min_interval_secs"] > 0 and m["refresh_max_feerate"] > 0, "invalid refresh bounds")
    insist(51 <= cover <= 100 and (cover != 100 or m["escape_feerate_floor"] == 0), "invalid coverage")
    insist(m["network"] == "regtest" and all("]tpub" in d.expression for d in (escape, hot)), "wrong network flavour")
    insist(escape.descriptor != hot.descriptor and escape.fingerprint != hot.fingerprint, "destination role collision")
    nodes = m["nodes"]
    insist(m["t"] >= 2 and len(nodes) == m["n"] == 2 * m["t"] - 1, "invalid federation shape")
    insist([n["node_id"] for n in nodes] == list(range(len(nodes))), "invalid node ids")
    signing = [n["signing_pubkey"] for n in nodes]
    insist(signing == sorted(set(signing)), "invalid signing key order")
    used, loopback = set(), set()
    for node in nodes:
        insist(node["channel_pubkey"] != m["coordinator_auth_pubkey"], "channel role collision")
        insist(bool(node["transport_endpoints"]), "empty endpoint list")
        for endpoint in node["transport_endpoints"]:
            match = re.fullmatch(r"((?:[0-9]{1,3}\.){3}[0-9]{1,3}|\[[0-9a-f:.]+\]|[a-z0-9.-]+):([1-9][0-9]*)", endpoint)
            insist(match is not None and int(match[2]) <= 65535 and endpoint not in used,
                   "invalid or shared endpoint")
            used.add(endpoint)
            loopback.add(match[1] == "127.0.0.1")
    insist(len(loopback) == 1, "endpoints mix loopback and routable addresses")


def independence(escape, hot, roles, max_index):
    escape_points = set(escape.points)
    insist(escape_points.isdisjoint(hot.points), "hot and escape key collision")
    for _, value in roles:
        insist(value not in escape_points, "escape cosigner key collision")
    compared = roles + [(f"hot point {i}", point) for i, point in enumerate(hot.points)]
    lines = [f"escape cosigner {escape.expression}", f"master fingerprint {escape.fingerprint}",
             f"hot master fingerprint {hot.fingerprint}", f"range 0..{max_index}, single branch"]
    lines.extend(f"{role} {point.hex()}" for role, point in compared)
    lines.extend(f"escape point {i} {point.hex()}" for i, point in enumerate(escape.points))
    lines.extend(["escape cosigner PASS", "overall PASS",
                  "Origins are supplied. Undisclosed ancestors, common seeds and device separation are unverifiable."])
    return "\n".join(lines) + "\n"


class HeldKey:
    """A member whose key the test holds and that never runs as a guardian process. Only an
    offline fixture has one; a running guardian's key exists in its own process alone."""

    def __init__(self, parent):
        self.scalar = scalar = guardian_steps(parent)[1]
        self.parent_pubkey, self.signing_pubkey = public(parent).hex(), public(scalar).hex()
        self.channel_pubkey = public(channel_scalar(scalar)).hex()

    def endorse(self, manifest, node, unsigned):
        return sign_endorsement(manifest, node, self.scalar)


def held_parent(inventory):
    """A parent secret the test draws. What it derives is scanned for as well."""
    parent = secret(inventory)
    middle, scalar = guardian_steps(parent)
    inventory.extend((middle, scalar, channel_scalar(scalar)))
    return parent


def held_keys(inventory):
    """The default members: keys the test draws, for fixtures that start no guardian."""
    def spawn(index, pins, endpoints, backend, coordinator):
        return HeldKey(held_parent(inventory))
    return spawn


@dataclass
class Vault:
    sealed: Path
    manifest: dict
    members: list = field(repr=False)
    configs: list = field(repr=False)
    recovery: list = field(repr=False)
    coordinator: bytes = field(repr=False)
    user: bytes = field(repr=False)
    pins: tuple = field(repr=False)
    destinations: tuple = field(repr=False)

    @property
    def spawned(self):
        """For each node id, the index of the host it was spawned on."""
        return [member.spawn_index for member in self.members]

    @property
    def signing_scalars(self):
        """The keys of the members the test holds, None for a guardian's own."""
        return [getattr(member, "scalar", None) for member in self.members]


def create(root, inventory, *, backends=(), listen_ports=None, refresh_interval=None,
           recovery_lock=RECOVERY_LOCK, hosts=("127.0.0.1",) * 5, spawn=None, people=None,
           timing=None, escape_operator=None, read_auth=False):
    """Birth, assemble, endorse and seal one fixture. `spawn(index, pins)` gives each member:
    by default a key the test holds; a test that starts nodes gives guardian processes, which
    enroll the two PINs and endorse their own entries. `people` is the user's secret and the three
    recovery ones, which are drawn without it."""
    listen_ports = (19000, 19001, 19002, 19003, 19004) if listen_ports is None else listen_ports
    normal, duress = b"1" + secret(inventory, 8).hex().encode(), b"9" + secret(inventory, 8).hex().encode()
    inventory.extend((normal, duress))
    spawn = spawn or held_keys(inventory)
    coordinator = secret(inventory)
    coordinator_point = public(coordinator)
    backend = {"rpc_addr": "127.0.0.1:18443", "auth": base64.b64encode(b"fixture:" + secret(inventory, 16).hex().encode()).decode()}
    members = []
    for index in range(5):
        member = spawn(index, (normal, duress), [f"{hosts[index]}:{listen_ports[index]}"],
                       backends[index] if backends else backend, coordinator)
        member.spawn_index = index
        members.append(member)
    # Node ids follow the signing keys, which a guardian draws only once it runs on its host. So
    # the host and port follow the member: the one spawned on host k serves at host k, port k.
    members.sort(key=lambda member: member.signing_pubkey)
    material = []
    for index, member in enumerate(members):
        spawned = member.spawn_index
        bundle = {"signing_pubkey": member.signing_pubkey, "channel_pubkey": member.channel_pubkey,
                  "transport_endpoints": [f"{hosts[spawned]}:{listen_ports[spawned]}"]}
        (root / f"node-public-{index}.json").write_text(dump(bundle))
        material.append(bundle)

    user_scalar, *recovery = people or [secret(inventory) for _ in range(4)]
    user = public(user_scalar)
    recover = [public(s) for s in recovery]
    escape = destination(inventory, FIXTURES["max_derivation_index"])
    hot = destination(inventory, FIXTURES["max_derivation_index"])
    for name, value in [("user", user)] + [(f"recovery-{i}", point) for i, point in enumerate(recover)]:
        (root / f"{name}-public.json").write_text(dump({"role": name.split("-")[0], "pubkey": value.hex()}))
    (root / "escape-public.json").write_text(dump({"role": "escape", "descriptor": escape.descriptor,
        "cosigners": [{"key": escape.expression, "master_fingerprint": escape.fingerprint}]}))

    nodes = [bundle | {"node_id": i} for i, bundle in enumerate(material)]
    node_points = [bytes.fromhex(node["signing_pubkey"]) for node in nodes]
    all_points = [user, *recover, *node_points, coordinator_point]
    insist(len(all_points) == len(set(all_points)), "vault role collision")
    vault_desc = checksum(f"wsh(or_i(and_v(v:pk({user.hex()}),multi({THRESHOLD},"
                          f"{','.join(p.hex() for p in node_points)})),and_v(v:older({recovery_lock}),"
                          f"multi(2,{','.join(p.hex() for p in recover)}))))")
    fixture = dict(FIXTURES)
    if refresh_interval is not None:
        fixture["refresh_min_interval_secs"] = refresh_interval
    manifest = {name: value for name, value in fixture.items() if name not in
                ("hold_secs", "max_commitment_age_secs", "duress_delay_secs")}
    manifest.update(wallet_id=sha256(vault_desc.encode()).hex(), vault_descriptor=vault_desc,
                    coordinator_auth_pubkey=coordinator_point.hex(), escape_descriptor=escape.descriptor,
                    hot_allowlist=[hot.descriptor], t=THRESHOLD, n=len(nodes), recovery_timelock=recovery_lock,
                    max_msg_bytes=MAX_MSG_BYTES, nodes=nodes)
    validate_policy(manifest, escape, hot)
    roles = list(zip(["user", "recovery 0", "recovery 1", "recovery 2", *[f"node {i}" for i in range(5)],
                      "coordinator"], all_points))
    report = independence(escape, hot, roles, FIXTURES["max_derivation_index"])
    manifest["manifest_hash"] = manifest_hash(manifest)

    configs = []
    for node, member in zip(nodes, members, strict=True):
        top = fixture | {"descriptor": vault_desc, "escape_descriptor": escape.descriptor,
            "allowlist": [hot.descriptor, escape.descriptor], "coordinator_auth_pubkey": coordinator_point.hex(),
            "listen_port": int(node["transport_endpoints"][0].rsplit(":", 1)[1])}
        if timing is not None:
            top.update(timing)
        if read_auth:
            top["read_auth"] = True
        configs.append([top, {"node_id": node["node_id"], "expected_manifest_hash": manifest["manifest_hash"],
                              "max_msg_bytes": MAX_MSG_BYTES}, None,
                        backends[member.spawn_index] if backends else backend])
    endorse(members, manifest, nodes, configs, escape_operator)
    peer_entries = peers(nodes)
    for config in configs:
        config[2] = peer_entries
    configs = [tuple(config) for config in configs]

    # Publish the complete verified set with a single same-filesystem rename.
    validate_policy(manifest, escape, hot)
    insist(sha256(vault_desc.encode()).hex() == manifest["wallet_id"], "wrong wallet id")
    insist(public(coordinator).hex() == manifest["coordinator_auth_pubkey"], "wrong coordinator key")
    insist(manifest_hash(manifest) == manifest["manifest_hash"], "wrong manifest hash")
    for node in nodes:
        verify_endorsement(manifest, node)
    files = {"descriptor.txt": vault_desc + "\n", "wallet-id.txt": manifest["wallet_id"] + "\n",
             "manifest-hash.txt": manifest["manifest_hash"] + "\n",
             "coordinator-auth.pubkey": coordinator_point.hex() + "\n", "manifest.json": dump(manifest),
             "descriptor-backup.json": dump({"vault_descriptor": vault_desc, "network": "regtest"}),
             "configuration.toml": config_text(*configs[0], operator=escape_operator)}
    insist(not names_pin_role(files["configuration.toml"]), "node configuration names a PIN role")
    index = {name: sha256(value.encode()).hex() for name, value in files.items()}
    files["backup-index.json"] = dump({"generation": manifest["manifest_hash"], "files": index})
    sealed = root / "sealed"
    insist(not sealed.exists(), "sealed set already exists")
    stage = Path(tempfile.mkdtemp(prefix=".seal-", dir=root))
    try:
        for name, value in files.items():
            (stage / name).write_text(value)
        stage.rename(sealed)
    finally:
        if stage.exists():
            wipe_tree(stage)
    record = root / "record"
    record.mkdir()
    (record / "independence.txt").write_text(report)
    return Vault(sealed, manifest, members, configs, recovery, coordinator, user_scalar,
                 (normal, duress), (escape, hot))


def peers(nodes):
    return [{"node_id": node["node_id"], "signing_pubkey": node["signing_pubkey"],
             "channel_pubkey": node["channel_pubkey"], "channel_endorsement": node.get("channel_endorsement", ""),
             "endpoints": node["transport_endpoints"]} for node in nodes]


def endorse(members, manifest, nodes, configs, operator=None):
    """Every fixture member endorses the identical unsigned configuration."""
    unsigned = peers([{key: value for key, value in node.items() if key != "channel_endorsement"} for node in nodes])
    top, channel, _, _ = configs[0]
    text = config_text(top, channel | {"expected_manifest_hash": manifest["manifest_hash"]}, unsigned, operator=operator)
    for member, node in zip(members, nodes, strict=True):
        node["channel_endorsement"] = member.endorse(manifest, node, text)
        verify_endorsement(manifest, node)


def startups(vault):
    manifest = json.loads((vault.sealed / "manifest.json").read_text())
    configuration = (vault.sealed / "configuration.toml").read_text()
    for node_id, (peer, member) in enumerate(zip(manifest["nodes"], vault.members, strict=True)):
        insist(peer["node_id"] == node_id, "sealed manifest node order differs")
        yield node_id, configuration, member


class Termination:
    """Unwind on SIGTERM, and let the evidence scan and tmpfs cleanup finish."""

    def __init__(self):
        self.requested = False
        self.cleaning = False

    def __call__(self, _signum, _frame):
        first = not self.requested
        self.requested = True
        if first and not self.cleaning:
            self.check()

    def check(self):
        if self.requested:
            raise InterruptedError("terminated during the ceremony")


def filesystem(path):
    return subprocess.check_output(["stat", "--file-system", "--format=%T", path], text=True).strip()


def open_to_wipe(file):
    """`file`, open for writing. A killed guardian's program stays busy for some milliseconds after the guardian
    is reaped if another process reads its `/proc` entry just then."""
    end = monotonic() + 5
    while True:
        try:
            return file.open("r+b", buffering=0)
        except OSError as error:
            if error.errno != errno.ETXTBSY or monotonic() >= end:
                raise
        sleep(0.01)


def wipe_tree(path):
    for file in path.rglob("*"):
        if file.is_file() and not file.is_symlink():
            with open_to_wipe(file) as handle:
                remaining = file.stat().st_size
                while remaining:
                    size = min(remaining, 65536)
                    handle.write(bytes(size))
                    remaining -= size
    shutil.rmtree(path)


@contextmanager
def ram_folder(prefix="btc-policy-vault-", record=None):
    for base in [Path("/dev/shm"), Path("/run/user/1000")]:
        if base.is_dir() and os.access(base, os.W_OK):
            kind = filesystem(base)
            if kind in ("tmpfs", "ramfs"):
                path = Path(tempfile.mkdtemp(prefix=prefix, dir=base))
                break
    else:
        raise ValueError("no writable tmpfs for the ceremony")
    try:
        if record is not None:
            record.write_text(f"{path} {kind}\n")
        yield path
    finally:
        try:
            wipe_tree(path)
            insist(not path.exists(), "temporary ceremony folder survived cleanup")
        finally:
            if record is not None:
                with record.open("a") as output:
                    print(f"{path}: {'present' if path.exists() else 'removed'}", file=output)


def scan_evidence(folder, inventory, excluded=()):
    markers = {spelling for value in inventory for spelling in
               (value, value.hex().encode(), value.hex().upper().encode())}
    short_markers = {}
    for marker in markers:
        if len(marker) <= 32:
            short_markers.setdefault(len(marker), set()).add(marker)

    def contains_marker(text):
        if len(text) > 32:
            return any(marker in text for marker in markers)
        # Most base64 fragments are short. Look up each possible window by length.
        return any(text[start:start + width] in values
                   for width, values in short_markers.items()
                   for start in range(len(text) - width + 1))

    files = []
    for directory, dirs, entries in os.walk(folder):
        parent = Path(directory)
        if parent == folder:
            dirs[:] = [name for name in dirs if name not in excluded]
        files.extend(parent / name for name in entries if not (parent / name).is_symlink())
    for entry in files:
        text = entry.read_bytes()
        segments = re.finditer(rb"[A-Za-z0-9+/_-]{11,}={0,2}", text)
        if contains_marker(text):
            raise ValueError("evidence scan found a ceremony secret")
        for segment in segments:
            # The first three offsets cover base64 runs adjacent to identifier text.
            for offset in range(4):
                encoded = segment[0][offset:].rstrip(b"=")
                if len(encoded) % 4 == 1:
                    encoded = encoded[:-1]
                decoded = base64.b64decode(encoded + b"=" * (-len(encoded) % 4), altchars=b"-_")
                if contains_marker(decoded):
                    raise ValueError("evidence scan found a ceremony secret")
    return len(files), len(inventory)


def public_evidence(folder, vault, allow_weak_kdf):
    for name in ("manifest.json", "descriptor.txt", "wallet-id.txt", "manifest-hash.txt",
                 "coordinator-auth.pubkey", "configuration.toml", "descriptor-backup.json", "backup-index.json"):
        shutil.copyfile(vault.sealed / name, folder / name)
    shutil.copyfile(vault.sealed.parent / "record" / "independence.txt", folder / "independence.txt")
    cost = "WARNING: weak test KDF enabled" if allow_weak_kdf else "Production PIN slot KDF floor"
    fixtures = [cost, "Fixture hold, expiry and refresh values:", dump(FIXTURES).rstrip()]
    fixtures.extend(f"node {i}: signing key held by the test fixture" for i in range(len(vault.members)))
    fixtures.extend([
        "The coordinator secret needs a separate backup. Losing it disables Normal spending.",
        "Duress delay is a ceiling. The fixture's is one second.",
        "Replacement rung ceiling: 0 percent. The base Escape has its own fee policy.",
        "Recovery timelock: 180 days.",
    ])
    (folder / "ceremony.txt").write_text("\n".join(fixtures) + "\n")


def reseal_local(vault, node_changes, endpoints=(), **manifest_changes):
    """Node 0's configuration for a changed manifest, endorsed again by every member."""
    nodes = [dict(peer) for peer in vault.manifest["nodes"]]
    nodes[0].update(node_changes)
    for row, pinned in zip(nodes, endpoints):
        row["transport_endpoints"] = pinned
    manifest = vault.manifest | manifest_changes | {"nodes": nodes}
    manifest["manifest_hash"] = manifest_hash(manifest)
    if "hot_allowlist" in manifest_changes:
        manifest_changes["allowlist"] = [*manifest_changes.pop("hot_allowlist"), manifest["escape_descriptor"]]
    message = {key: manifest_changes.pop(key) for key in ("max_msg_bytes",) if key in manifest_changes}
    configs = [(top | manifest_changes, local | message, None, backend) for top, local, _, backend in vault.configs]
    endorse(vault.members, manifest, nodes, configs)
    top, local, _, backend = vault.configs[0]
    return (top | manifest_changes, local | message | {"expected_manifest_hash": manifest["manifest_hash"]},
            peers(nodes), backend)


def nested(depth, points, checked=checksum):
    """A destination `depth` expressions deep on `MAN-39`'s count: wsh, each or_i, and_v, v and pk."""
    script = f"and_v(v:pk({points[0]}),pk({points[1]}))"
    for index in range(depth - 4):
        script = f"or_i(pk({points[2]}),{script})" if index % 2 else f"or_i({script},pk({points[2]}))"
    return checked(f"wsh({script})")


def config_cases(dirpath, vault, inventory):
    """Canonical configuration, timing boundaries, and the PIN slot reader."""
    dirpath.mkdir(mode=0o700)
    top, local, nodes, _ = vault.configs[0]
    signing, channel_key = (nodes[0][key] for key in ("signing_pubkey", "channel_pubkey"))
    normal, duress = vault.pins
    slots = pin_slots((normal, duress), WEAK_PIN_COSTS, inventory)
    cases = []

    def add(name, status=0, diagnostic="", *, full=None, values=None, budget=ATTEMPT_BUDGET,
            operator=None, held=slots, **loaded):
        filename = name + ".toml"
        text = full if full is not None else config_text(top | (values or {}), local, nodes, budget=budget, operator=operator)
        (dirpath / filename).write_text(text)
        cases.append({"name": name, "file": filename, "signing": signing, "channel": channel_key,
                      "status": status, "diagnostic": diagnostic, "slots": [slot_case(slot) for slot in held]} | loaded)

    probes = [{"pin": pin.hex(), "verdict": verdict} for pin, verdict in (
        (normal, "normal"), (duress, "duress"), (normal + b"0", "invalid"), (b"", "invalid"))]
    add("accepted", horizon=60, slack=180, listenHost="127.0.0.1", pins=probes)
    add("wrong-local-channel", 422, "configuration differs from this guardian's channel key or endpoints",
        channel=nodes[1]["channel_pubkey"])
    good = config_text(top, local, nodes)
    add("revision-four", 17, "unsupported protocol version (expected 5)", values={"protocol_version": 4})
    add("duplicate-table", 11, "duplicate TOML key or table", full=good + "\n[channel]\n")
    add("duplicate-key", 11, "duplicate TOML key or table", full="hold_secs = 1\n" + good)
    add("toml-syntax", 10, "invalid TOML configuration", full='allowlist = ["broken"\n')
    add("unknown-table", 12, "unknown TOML table", full=good + "\n[unknown]\n")
    add("oversize", 145, "a configuration holds at most 262144 bytes", full=good.ljust(262145))
    add("spaced-tables", 149, "configuration is not the canonical text for this vault",
        full=good.replace("[channel]", "[ channel ]"))
    add("read-auth-loopback", 128, "listen_addr and read_auth need routable endpoints", values={"read_auth": True})
    for name, status, diagnostic, bad, passed in (
            ("holdAge", 39, "hold must be shorter than maximum commitment age", {"hold_secs": 600}, {"hold_secs": 599, "combine_slack_secs": 20, "max_commitment_age_secs": 619}),
            ("combineSlack", 44, "combine slack must be at least 20 seconds", {"combine_slack_secs": 19}, {"combine_slack_secs": 20}),
            ("epsilonAge", 47, "epsilon exceeds maximum commitment age", {"epsilon_secs": 601}, {"epsilon_secs": 600}),
            ("duressZero", 146, "duress delay must be at least one second", {"duress_delay_secs": 0}, {"duress_delay_secs": 1}),
            ("duressAge", 48, "duress delay exceeds maximum commitment age", {"duress_delay_secs": 601}, {"duress_delay_secs": 600}),
            ("deliveryZero", 49, "delivery horizon must be positive", {"delivery_horizon_secs": 0}, {"delivery_horizon_secs": 1}),
            ("deliveryAge", 50, "delivery horizon must be shorter than maximum commitment age", {"delivery_horizon_secs": 600}, {"delivery_horizon_secs": 599}),
            ("holdSlack", 53, "hold and combine slack exceed maximum commitment age", {"hold_secs": 421}, {"hold_secs": 420})):
        add(name, status, diagnostic, values=bad)
        add(name + "-inside", values=passed)
    escape = {"recipient": 7, "endpoint": "127.0.0.1:19700"}
    add("escape-operator-horizon", 118, "escape operator needs a delivery horizon below the combine slack",
        values={"combine_slack_secs": 60}, operator=escape)
    add("escape-operator-window", operator=escape, values={"combine_slack_secs": 60, "delivery_horizon_secs": 59})
    add("escape-operator-credential", 14, "unknown configuration table key", operator=escape | {"credential_hex": "00" * 32})
    add("escape-operator-remote-unpinned", 119, "escape operator tls_pubkey_hex is 64 lowercase hex characters, required off loopback only",
        operator=escape | {"endpoint": "192.0.2.1:19700"})
    *main_escape, main_hot = (destination(inventory, top["max_derivation_index"], testnet=False) for _ in range(4))
    stated, own, rows, _ = reseal_local(vault, {}, network="bitcoin", escape_descriptor=checksum(
        f"wsh(and_v(v:older(2016),multi(2,{','.join(key.expression for key in main_escape)})))"),
                                       hot_allowlist=[main_hot.descriptor])
    add("escape-operator-mainnet", 147, "escape operator is for test networks only", full=config_text(stated, own, rows, operator=escape))
    for key, status, text, value in (("max_attempts", 70, "PIN attempt limit must be 1 to 1024", 0),
            ("window_secs", 71, "PIN attempt window must be positive", 0),
            ("backoff_schedule", 72, "PIN attempt backoff schedule must be nonempty", []),
            ("lockout_secs", 73, "PIN attempt lockout must be positive", 0)):
        add(key, status, text, budget=ATTEMPT_BUDGET | {key: value})
    for name in ("node_key_salt", "node_key_ops", "node_key_mem_kib", "pin_normal_hash", "pin_duress_hash", "pin_slots"):
        add(name.replace("_", "-"), 138, f"configuration holds the retired key {name}: the guardian keeps its "
            "keys and PIN slots in memory", full=f"{name} = 1\n" + good)
    add("pin-slots-table", 138, "configuration holds the retired key pin_slots: the guardian keeps its keys "
        "and PIN slots in memory", full=good + "\n[[pin_slots]]\n")
    add("pin-slots-swapped", held=slots[::-1], pins=probes)
    passes, memory, lanes, version = PIN_COST
    add("pin-slots-real-cost", held=pin_slots(vault.pins, [PIN_COST] * 2, inventory),
        pins=probes[:2], carrier=[version, passes, memory, lanes])
    flips = [0x02 if slot_reading(slot, normal)[0] else 0x80 for slot in slots]
    corrupt = [slot | {"role_mask": f"{int(slot['role_mask'], 16) ^ flip:02x}"} for slot, flip in zip(slots, flips)]
    add("pin-role-mask", held=corrupt, pins=[{"pin": pin.hex(), "verdict": "invalid"} for pin in vault.pins])
    for name, roles in (("pin-double-match", (0, 1)), ("pin-double-normal", (0, 0))):
        twin = [pin_slot(normal, role, cost, inventory) for role, cost in zip(roles, WEAK_PIN_COSTS, strict=True)]
        add(name, held=twin, pins=[{"pin": normal.hex(), "verdict": "duress"}, {"pin": duress.hex(), "verdict": "invalid"}])
    (dirpath / "cases.json").write_text(dump(cases))
    return len(cases)


def public_check(evidence, verifier, node_test, allow_weak_kdf, prefix, termination, inventory):
    evidence.mkdir(mode=0o700)
    config_error = None
    with ram_folder(prefix, evidence / "tmpfs.txt") as root, ExitStack() as stack:
        try:
            vault = create(root, inventory)
            public_evidence(evidence, vault, allow_weak_kdf)
            if verifier is not None:
                result = subprocess.run([verifier, "verify", vault.sealed], env={}, cwd=root,
                                        capture_output=True, check=False, timeout=60)
                (evidence / "verify.out").write_bytes(result.stdout)
                (evidence / "verify.err").write_bytes(result.stderr)
                insist(result.returncode == 0, "the public verifier refused the sealed set")
            if node_test is not None:
                case_dir = root / "cases"
                config_cases(case_dir, vault, inventory)
                result = subprocess.run([node_test, "config", case_dir], env={}, cwd=root,
                                        capture_output=True, check=False, timeout=60)
                (evidence / "config.out").write_bytes(result.stdout)
                (evidence / "config.err").write_bytes(result.stderr)
                if result.returncode != 0:
                    config_error = evidence / "config.err"
        finally:
            termination.cleaning = True
            files, secrets_held = scan_evidence(evidence, inventory)
            (evidence / "secret-scan.txt").write_text(f"PASS: {files} files, {secrets_held} secrets\n")
    termination.check()
    if config_error is not None:
        sys.stderr.write(config_error.read_text())
        raise ValueError("configuration suite failed")
    if node_test is not None:
        sys.stdout.write((evidence / "config.out").read_text())


def main(argv=None, termination=None, inventory=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--node-test", type=Path)
    parser.add_argument("--allow-weak-kdf", action="store_true")
    parser.add_argument("--tmpfs-prefix", default="btc-policy-vault-")
    args = parser.parse_args(argv)
    if args.allow_weak_kdf:
        print("WARNING: weak test KDF enabled", flush=True)
    verifier = args.verify.resolve() if args.verify else None
    node_test = args.node_test.resolve() if args.node_test else None
    if node_test is not None and not args.allow_weak_kdf:
        parser.error("the configuration suite requires --allow-weak-kdf")
    standalone = termination is None
    if standalone:
        termination = Termination()
        signal.signal(signal.SIGTERM, termination)
    try:
        public_check(args.evidence.resolve(), verifier, node_test, args.allow_weak_kdf, args.tmpfs_prefix,
                     termination, [] if inventory is None else inventory)
    except (ValueError, InterruptedError) as error:
        if not standalone:
            raise
        parser.exit(1, f"ceremony: {error}\n")
    finally:
        termination.cleaning = False
    print("Ceremony and evidence scan: PASS")


if __name__ == "__main__":
    main()
