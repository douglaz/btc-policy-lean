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


def config_text(top, channel, nodes, backend, budget=ATTEMPT_BUDGET):
    values = {name: value for name, value in top.items() if name != "pin_slots"}
    text = "# The unlisted node-local options use their documented defaults.\n" + assignments(values)
    for slot in top.get("pin_slots", ()):
        text += "\n[[pin_slots]]\n" + assignments(slot)
    if backend is not None:
        text += "\n[chain_backend]\n" + assignments(backend)
    if budget is not None:
        text += "\n[pin_attempt_budget]\n" + assignments(budget)
    if channel is not None:
        text += "\n[channel]\n" + assignments(channel)
        for node in nodes:
            text += "\n[[channel.nodes]]\n" + assignments(node)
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
    def spawn(index, pins):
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
           recovery_lock=RECOVERY_LOCK, hosts=("127.0.0.1",) * 5, spawn=None, people=None):
    """Birth, assemble, endorse and seal one fixture. `spawn(index, pins)` gives each member:
    by default a key the test holds; a test that starts nodes gives guardian processes, which
    enroll the two PINs and endorse their own entries. `people` is the user's secret and the three
    recovery ones, which are drawn without it."""
    insist(filesystem(root) in ("tmpfs", "ramfs"), "ceremony requires volatile storage")
    listen_ports = (19000, 19001, 19002, 19003, 19004) if listen_ports is None else listen_ports
    normal, duress = b"1" + secret(inventory, 8).hex().encode(), b"9" + secret(inventory, 8).hex().encode()
    inventory.extend((normal, duress))
    spawn = spawn or held_keys(inventory)
    members = []
    for index in range(5):
        member = spawn(index, (normal, duress))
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

    coordinator = secret(inventory)
    coordinator_point = public(coordinator)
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

    backend_password = secret(inventory, 16).hex()
    backend = {"rpc_addr": "127.0.0.1:18443", "auth": base64.b64encode(
        f"fixture:{backend_password}".encode()).decode()}
    configs = []
    for node, member in zip(nodes, members, strict=True):
        top = fixture | {"descriptor": vault_desc, "escape_descriptor": escape.descriptor,
            "allowlist": [hot.descriptor, escape.descriptor], "coordinator_auth_pubkey": coordinator_point.hex(),
            "listen_port": int(node["transport_endpoints"][0].rsplit(":", 1)[1])}
        configs.append([top, {"node_id": node["node_id"], "expected_manifest_hash": manifest["manifest_hash"],
                              "max_msg_bytes": MAX_MSG_BYTES}, None,
                        backends[member.spawn_index] if backends else backend])
    endorse(members, manifest, nodes, configs)
    for node in nodes:
        (root / f"endorsement-{node['node_id']}.txt").write_text(node["channel_endorsement"] + "\n")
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
             "independence.txt": report}
    sealed = root / "sealed"
    insist(not sealed.exists(), "sealed set already exists")
    stage = Path(tempfile.mkdtemp(prefix=".seal-", dir=root))
    try:
        backup = stage / "backup"
        backup.mkdir(mode=0o700)
        for name, value in files.items():
            (stage / name).write_text(value)
            (backup / name).write_text(value)
        (backup / "README.txt").write_text("Back up the coordinator secret separately. Losing it disables Normal spending.\n")
        write_private(backup / "coordinator-auth.secret", coordinator.hex() + "\n")
        for index, values in enumerate(configs):
            text = config_text(*values)
            insist(not names_pin_role(text), "node configuration names a PIN role")
            write_private(stage / f"node-{index}.toml", text)
        # The target is nonempty after any concurrent successful publication, so rename refuses it.
        stage.rename(sealed)
    finally:
        if stage.exists():
            wipe_tree(stage)
    return Vault(sealed, manifest, members, configs, recovery, coordinator, user_scalar,
                 (normal, duress), (escape, hot))


def peers(nodes):
    return [{"node_id": node["node_id"], "signing_pubkey": node["signing_pubkey"],
             "channel_pubkey": node["channel_pubkey"], "channel_endorsement": node.get("channel_endorsement", ""),
             "endpoints": node["transport_endpoints"]} for node in nodes]


RPC_PLACEHOLDER = "REPLACE-ON-THE-GUARDIAN:base64-of-rpcuser:rpcpassword"


def endorse(members, manifest, nodes, configs):
    """Each member endorses its own entry of `manifest`, given its public unsigned template."""
    unsigned = peers([{key: value for key, value in node.items() if key != "channel_endorsement"} for node in nodes])
    for member, node, (top, local, _, backend) in zip(members, nodes, configs, strict=True):
        template = config_text(top, local | {"expected_manifest_hash": manifest["manifest_hash"]}, unsigned,
                               backend and backend | {"auth": RPC_PLACEHOLDER})
        node["channel_endorsement"] = member.endorse(manifest, node, template)
        verify_endorsement(manifest, node)


def template_of(config):
    """The public unsigned template of a configuration."""
    for name, hole in (("auth", RPC_PLACEHOLDER), ("bearer_hex", "REPLACE-ON-THE-GUARDIAN:64-hex-read-credential"),
                       ("credential_hex", "REPLACE-ON-THE-GUARDIAN:64-hex-shared-with-the-escape-wallet"),
                       ("channel_endorsement", "")):
        config = re.sub(rf'^{name} = ".*"$', f'{name} = "{hole}"', config, flags=re.M)
    return config


def startups(vault):
    manifest = json.loads((vault.sealed / "manifest.json").read_text())
    for node_id, (peer, member) in enumerate(zip(manifest["nodes"], vault.members, strict=True)):
        insist(peer["node_id"] == node_id, "sealed manifest node order differs")
        path = vault.sealed / f"node-{node_id}.toml"
        insist(path.stat().st_mode & 0o777 == 0o600, "configuration is not owner-only")
        output = (f"node_id {node_id}\nsigning_pubkey {peer['signing_pubkey']}\n"
                  f"channel_pubkey {peer['channel_pubkey']}\n"
                  "started deadline thread, release and watch drivers\nserving point reached\n").encode()
        yield node_id, path, member, output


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
                 "coordinator-auth.pubkey", "independence.txt", "descriptor-backup.json"):
        shutil.copyfile(vault.sealed / name, folder / name)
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
    insist(not names_pin_role('[chain_backend]\nauth = "AnormalA"\n'), "a value looks like a PIN role label")
    insist(names_pin_role('pin_normal_hash = "00"\n') and names_pin_role('[[duress_slot]]\n'),
           "a PIN role label was missed")
    dirpath.mkdir(mode=0o700)
    top, local, nodes, backend = vault.configs[0]
    signing = nodes[0]["signing_pubkey"]
    channel_key = nodes[0]["channel_pubkey"]
    manifest = vault.manifest
    cases = []

    # The guardian enrolls its slots in memory and hands them to the parser beside the file.
    normal, duress = vault.pins
    slots = pin_slots((normal, duress), WEAK_PIN_COSTS, inventory)

    def add(name, status, diagnostic, *, full=None, top_values=top, channel=local,
            peers=nodes, rpc=backend, budget=ATTEMPT_BUDGET, local_signing=signing,
            local_channel=channel_key, held=slots, **loaded):
        filename = name + ".toml"
        text = full if full is not None else config_text(top_values, channel, peers, rpc, budget)
        write_private(dirpath / filename, text)
        cases.append({"name": name, "file": filename, "signing": local_signing,
                      "channel": local_channel, "status": status, "diagnostic": diagnostic,
                      "slots": [slot_case(slot) for slot in held]} | loaded)

    # A configuration that omits both timing keys leaves (T + 60, T + 180] for an Escape export.
    probes = [{"pin": pin.hex(), "verdict": verdict} for pin, verdict in (
        (normal, "normal"), (duress, "duress"), (normal + b"0", "invalid"), (b"", "invalid"))]
    add("accepted", 0, "", horizon=60, slack=180, listenHost=nodes[0]["endpoints"][0].partition(":")[0], pins=probes)
    valid = config_text(top, local, nodes, backend)
    # MAN-7 and MAN-8: a sealed field with a default may be left out. It then counts as the
    # default, so a manifest that seals another value is refused.
    defaults = {"refresh_min_interval_secs": 2592000, "refresh_max_feerate": 100, "escape_coverage_pct": 95,
                "escape_feerate_floor": 1, "max_msg_bytes": 1048576}
    for name, value in defaults.items():
        for kind, sealed in (("default", {}), ("override", {name: 80 if name == "escape_coverage_pct" else value + 1})):
            stated, own, rows, _ = reseal_local(vault, {}, **defaults | sealed)
            omitted = ({key: v for key, v in stated.items() if key != name},
                       {key: v for key, v in own.items() if key != name}, rows, backend)
            add(f"sealed-{kind}-{name.replace('_', '-')}", 0, "", full=config_text(stated, own, rows, backend))
            add(f"omitted-{kind}-{name.replace('_', '-')}", *((0, "") if kind == "default" else
                (115, "sealed public manifest refused: manifest-hash-mismatch")), full=config_text(*omitted))
    stated, own, rows, _ = reseal_local(vault, {}, **defaults)
    add("omitted-every-default", 0, "", full=config_text(
        {key: v for key, v in stated.items() if key not in defaults},
        {key: v for key, v in own.items() if key not in defaults}, rows, backend))
    spaced = valid.replace("[chain_backend]", "[ chain_backend ]").replace(
        "[channel]", "[ channel ]").replace("[[channel.nodes]]", "[[ channel . nodes ]]").replace(
        "[pin_attempt_budget]", "[ pin_attempt_budget ]")
    add("spaced-tables", 0, "", full=spaced)
    add("duplicate-table", 11, "duplicate TOML key or table", full=valid + "\n[channel]\n")
    add("duplicate-key", 11, "duplicate TOML key or table", full="listen_port = 1\n" + valid)
    add("toml-syntax", 10, "invalid TOML configuration", full='allowlist = ["broken"\n')
    add("unknown-table", 12, "unknown TOML table", full=valid + "\n[unknown]\n")
    credential, tls_key = "5a" * 32, "3c" * 32
    operator = f'\n[escape_operator]\nendpoint = "127.0.0.1:19700"\ncredential_hex = "{credential}"\nrecipient = 7\n'
    remote = operator.replace("127.0.0.1:19700", "10.25.0.9:19700")
    pinned = f'tls_pubkey_hex = "{tls_key}"\n'
    # Export happens strictly past T + delivery_horizon_secs and within T + combine_slack_secs.
    add("escape-operator", 0, "", full=valid + operator, horizon=60, slack=180)
    for name, horizon, slack in (("horizon", 60, 60), ("horizon-above", 61, 60), ("horizon-default-slack", 180, None)):
        timing = {"delivery_horizon_secs": horizon} | ({} if slack is None else {"combine_slack_secs": slack})
        add(f"escape-operator-{name}", 118, "escape operator needs a delivery horizon below the combine slack",
            full=config_text(top | timing, local, nodes, backend) + operator)
    add("escape-operator-window", 0, "", horizon=59, slack=60,
        full=config_text(top | {"delivery_horizon_secs": 59, "combine_slack_secs": 60}, local, nodes, backend) + operator)
    endpoint_refusal = "escape operator endpoint must be 127.0.0.1 or a routable host, with a nonzero port"
    for name, endpoint in (("loopback-other", "127.0.0.2:19700"), ("zero-port", "127.0.0.1:0"),
                           ("unspecified", "0.0.0.0:19700"), ("name-localhost", "localhost:19700"),
                           ("name-uppercase", "Custodian:19700"), ("ipv6-loopback", "[::1]:19700"),
                           ("ipv6-noncanonical", "[fd00:0::9]:19700")):
        add(f"escape-operator-endpoint-{name}", 116, endpoint_refusal,
            full=valid + operator.replace("127.0.0.1:19700", endpoint))
    for name, value in (("short", credential[2:]), ("uppercase", credential.upper()), ("base64", "b3BlcmF0b3I6c2VjcmV0")):
        add(f"escape-operator-credential-{name}", 117, "escape operator credential_hex must be 64 lowercase hex characters",
            full=valid + operator.replace(credential, value))
    add("escape-operator-key", 14, "unknown configuration table key", full=valid + operator + "unknown = 1\n")
    add("escape-operator-old-key", 14, "unknown configuration table key", full=valid + operator + 'auth = "b3A6cw=="\n')
    for missing in ("endpoint", "credential_hex", "recipient"):
        add(f"escape-operator-missing-{missing}", 15, "missing required configuration key", full=valid + "".join(
            line + "\n" for line in operator.splitlines() if not line.startswith(missing)))
    tls_refusal = "escape operator tls_pubkey_hex is 64 lowercase hex characters, required off loopback only"
    add("escape-operator-remote", 0, "", full=valid + remote + pinned)
    for name, endpoint in (("name", "custodian.vault.test:19700"), ("ipv6", "[fd00::9]:19700")):
        add(f"escape-operator-remote-{name}", 0, "", full=valid + operator.replace("127.0.0.1:19700", endpoint) + pinned)
        add(f"escape-operator-remote-{name}-unpinned", 119, tls_refusal,
            full=valid + operator.replace("127.0.0.1:19700", endpoint))
    add("escape-operator-remote-unpinned", 119, tls_refusal, full=valid + remote)
    add("escape-operator-loopback-pinned", 119, tls_refusal, full=valid + operator + pinned)
    add("escape-operator-tls-key", 119, tls_refusal, full=valid + remote + pinned.replace(tls_key, tls_key[2:]))

    # The routable form: every node on its own address, all on the first node's port.
    port = top["listen_port"]
    hosts = [f"10.25.0.{index + 1}:{port}" for index in range(len(nodes))]
    wide = reseal_local(vault, {}, [[host] for host in hosts])
    routable = config_text(*wide)
    bearer = "7c" * 32
    read_auth = f'\n[read_auth]\nbearer_hex = "{bearer}"\n'
    add("routable", 0, "", full=routable, listenHost="10.25.0.1")
    add("routable-read-auth", 0, "", full=routable + read_auth)
    add("routable-operator", 0, "", full=routable + remote + pinned + read_auth)
    for name, value in (("short", bearer[2:]), ("uppercase", bearer.upper())):
        add(f"read-auth-{name}", 126, "read_auth bearer_hex must be 64 lowercase hex characters",
            full=routable + read_auth.replace(bearer, value))
    add("read-auth-key", 14, "unknown configuration table key", full=routable + read_auth + "unknown = 1\n")
    add("read-auth-missing", 15, "missing required configuration key", full=routable + "\n[read_auth]\n")
    add("read-auth-duplicate", 11, "duplicate TOML key or table", full=routable + read_auth + read_auth)
    reuse = "read credential repeats a key, a PIN, a PIN digest or another credential"
    for name, value, extra in (("coordinator", top["coordinator_auth_pubkey"][2:], ""),
                               ("coordinator-scalar", vault.coordinator.hex(), ""),
                               *((f"pin-verifier-{index}", slot["verifier"], "") for index, slot in enumerate(slots)),
                               ("operator", credential, remote + pinned)):
        add(f"read-auth-{name}", 127, reuse, full=routable + extra + read_auth.replace(bearer, value))
    pin_reuse = pin_slots((bearer.encode(), duress), WEAK_PIN_COSTS, inventory)
    for index, order in enumerate((pin_reuse, pin_reuse[::-1])):
        add(f"read-auth-pin-{index}", 127, reuse, full=routable + read_auth, held=order)
    only_routable = "listen_addr and read_auth need routable endpoints"
    add("read-auth-loopback", 128, only_routable, full=valid + read_auth)
    add("listen-addr-loopback-form", 128, only_routable, top_values=top | {"listen_addr": f"0.0.0.0:{port}"})
    add("listen-addr", 0, "", full=config_text(wide[0] | {"listen_addr": f"0.0.0.0:{port}"}, *wide[1:]),
        listenHost="0.0.0.0")
    for name, value, host in (("ipv6-wildcard", f"[::]:{port}", "::"), ("ipv6", f"[fd00::1]:{port}", "fd00::1"),
                              ("ipv4", f"10.25.0.9:{port}", "10.25.0.9")):
        add(f"listen-addr-{name}", 0, "", full=config_text(wide[0] | {"listen_addr": value}, *wide[1:]),
            listenHost=host)
    for name, value in (("port", f"10.25.0.1:{port + 1}"), ("loopback", f"127.0.0.1:{port}"),
                        ("name", f"node0.vault.test:{port}"), ("ipv6-port", f"[::]:{port + 1}"),
                        ("ipv6-loopback", f"[::1]:{port}"), ("ipv6-noncanonical", f"[FD00::1]:{port}"),
                        ("ipv6-unbracketed", f"fd00::1:{port}"), ("ipv6-mapped-wildcard", f"[::ffff:0.0.0.0]:{port}")):
        add(f"listen-addr-{name}", 125, "listen_addr must be 0.0.0.0, [::] or a routable IP literal, with the listen port",
            full=config_text(wide[0] | {"listen_addr": value}, *wide[1:]))
    # Every routable host form, pinned by the node itself and by its peers. The listener
    # binds the node's own first host unless listen_addr names another.
    others = [f"[fd00::2]:{port}", f"node2.vault.test:{port}", f"10.25.0.4:{port}", f"[::ffff:192.0.2.5]:{port}"]
    for name, own, host in (("ipv6", f"[fd00::1]:{port}", "fd00::1"), ("name", f"node0.vault.test:{port}", "node0.vault.test"),
                            ("ipv6-mapped", f"[::ffff:192.0.2.1]:{port}", "::ffff:192.0.2.1")):
        forms = reseal_local(vault, {}, [[own, f"10.25.0.1:{port}"], *[[other] for other in others]])
        add(f"routable-{name}", 0, "", full=config_text(*forms), listenHost=host)
        add(f"routable-{name}-own-port", 99, "local endpoints omit the listen port",
            full=config_text(forms[0] | {"listen_port": port + 1}, *forms[1:]))
    for name, node, pinned_set in (
        ("mixed", 1, [[hosts[0]]]), ("mixed-own", 0, [[hosts[0], nodes[0]["endpoints"][0]]]),
        ("mixed-ipv6", 1, [[f"[fd00::1]:{port}"]]), ("mixed-name", 1, [[f"node0.vault.test:{port}"]]),
        ("routable-shared", 1, [[hosts[0]], [hosts[0]], *[[host] for host in hosts[2:]]]),
        ("routable-shared-ipv6", 1, [[f"[fd00::1]:{port}"], [f"[fd00::1]:{port}"], *[[host] for host in hosts[2:]]]),
        ("routable-shared-name", 1, [[f"node0.vault.test:{port}"], [f"node0.vault.test:{port}"],
                                     *[[host] for host in hosts[2:]]]),
        *((name, 0, [[f"{host}:{port}"], *[[host] for host in hosts[1:]]]) for name, host in (
            ("unspecified", "0.0.0.0"), ("loopback-net", "127.0.0.2"),
            ("ipv6-loopback", "[::1]"), ("ipv6-unspecified", "[::]"), ("ipv6-mapped-loopback", "[::ffff:127.0.0.1]"),
            ("ipv6-mapped-unspecified", "[::ffff:0.0.0.0]"), ("ipv6-uppercase", "[FD00::1]"),
            ("ipv6-uncompressed", "[fd00:0:0:0:0:0:0:1]"), ("ipv6-zone", "[fe80::1%eth0]"),
            ("ipv6-unbracketed", "fd00::1"), ("name-localhost", "localhost"), ("name-under-localhost", "node0.localhost"),
            ("name-uppercase", "Node0.vault.test"), ("name-trailing-dot", "node0.vault.test."),
            ("name-numeric", "256.1.1.1"), ("name-hyphen", "-node0.vault.test"))),
        ("routable-zero-port", 0, [["node0.vault.test:0"], *[[host] for host in hosts[1:]]]),
    ):
        add(f"endpoint-{name}", 115, f"sealed public manifest refused: node-endpoint:{node}",
            full=config_text(*reseal_local(vault, {}, pinned_set)))
    add("routable-own-port", 99, "local endpoints omit the listen port",
        full=config_text(wide[0] | {"listen_port": port + 1}, *wide[1:]))
    add("protocol-before-unknown", 17, "unsupported protocol version (expected 5)", full=valid.replace("protocol_version = 5",
        "protocol_version = 3\nunknown_key = 1"))
    add("network-allow-set", 18, "allowed networks are bitcoin, signet and regtest", top_values=top | {"network": "testnet3"})
    for name, status, diagnostic, field_name, value in (
        ("unknownTopKey", 13, "unknown top-level configuration key", "unknown_key", "unknown"),
        ("type", 16, "wrong configuration value type or integer width", "hold_secs", "wrong type"),
        ("missing", 15, "missing required configuration key", "hold_secs", None),
        ("version", 17, "unsupported protocol version (expected 5)", "protocol_version", 3),
        ("revision-four", 17, "unsupported protocol version (expected 5)", "protocol_version", 4),
        ("network", 18, "allowed networks are bitcoin, signet and regtest", "network", "testnet4"),
        ("coordinatorKey", 115, "sealed public manifest refused: coordinator-point", "coordinator_auth_pubkey", "020000000000000000000000000000000000000000000000000000000000000000"),
        ("descriptorSyntax", 24, "invalid vault descriptor", "descriptor", "this is invalid"),
        ("holdAge", 39, "hold must be shorter than maximum commitment age", "hold_secs", 600),
        ("windowAge", 40, "hot window must cover maximum commitment age", "max_commitment_age_secs", 172801),
        ("zeroTxCap", 115, "sealed public manifest refused: policy-range:hot_max_per_tx", "hot_max_per_tx", 0),
        ("zeroWindowCap", 115, "sealed public manifest refused: policy-range:hot_max_per_tx", "hot_max_per_window", 0),
        ("hotCaps", 115, "sealed public manifest refused: policy-range:hot_max_per_tx", "hot_max_per_tx", 100000001),
        ("combineSlack", 44, "combine slack must be at least 20 seconds", "combine_slack_secs", 19),
        ("refreshInterval", 115, "sealed public manifest refused: policy-range:refresh_min_interval_secs", "refresh_min_interval_secs", 0),
        ("refreshFee", 115, "sealed public manifest refused: policy-range:refresh_max_feerate", "refresh_max_feerate", 0),
        ("epsilonAge", 47, "epsilon exceeds maximum commitment age", "epsilon_secs", 601),
        ("duressZero", 146, "duress delay must be at least one second", "duress_delay_secs", 0),
        ("duressMissing", 15, "missing required configuration key", "duress_delay_secs", None),
        ("duressAge", 48, "duress delay exceeds maximum commitment age", "duress_delay_secs", 601),
        ("deliveryZero", 49, "delivery horizon must be positive", "delivery_horizon_secs", 0),
        ("deliveryAge", 50, "delivery horizon must be shorter than maximum commitment age", "delivery_horizon_secs", 600),
        ("coverage", 115, "sealed public manifest refused: policy-range:escape_coverage_pct", "escape_coverage_pct", 50),
        ("completeCoverage", 115, "sealed public manifest refused: policy-range:escape_feerate_floor", "escape_coverage_pct", 100),
        ("holdSlack", 53, "hold and combine slack exceed maximum commitment age", "hold_secs", 550),
        ("escapeAbsent", 54, "escape descriptor is absent from the allowlist", "allowlist", []),
        ("escapeDescriptor", 55, "invalid escape destination descriptor", "escape_descriptor", "unknown()"),
        ("allowDescriptor", 56, "invalid allowlist destination descriptor", "allowlist", ["unknown()"]),
    ):
        altered = top | {field_name: value}
        if value is None:
            del altered[field_name]
        add(name, status, diagnostic, top_values=altered)
    for name, status, diagnostic, field_name, value in (
        ("concurrency", 81, "channel concurrency bound is unrepresentable", "max_concurrent_channel_requests", 18446744073709551616),
        ("sendDeadline", 82, "channel send deadline must be positive", "per_send_deadline_secs", 0),
        ("ownId", 93, "local channel node id is out of range", "node_id", 5),
        ("manifestExpected", 115, "sealed public manifest refused: manifest-hash-mismatch", "expected_manifest_hash", "00"),
        ("manifestMismatch", 115, "sealed public manifest refused: manifest-hash-mismatch", "expected_manifest_hash", "0000000000000000000000000000000000000000000000000000000000000000"),
    ):
        add(name, status, diagnostic, channel=local | {field_name: value})
    for name, status, diagnostic, field_name, value in (
        ("unknownTableKey", 14, "unknown configuration table key", "unknown_key", "unknown"),
        ("backendAddress", 75, "invalid chain backend RPC socket address", "rpc_addr", "127.0.0.1:99999"),
        ("backendAuth", 76, "chain backend auth must encode user:password in base64", "auth", "YQo="),
    ):
        add(name, status, diagnostic, rpc=backend | {field_name: value})
    for name, status, diagnostic, field_name, value in (
        ("attempts", 70, "PIN attempt limit must be 1 to 1024", "max_attempts", 0),
        ("attemptWindow", 71, "PIN attempt window must be positive", "window_secs", 0),
        ("attemptBackoff", 72, "PIN attempt backoff schedule must be nonempty", "backoff_schedule", []),
        ("attemptLockout", 73, "PIN attempt lockout must be positive", "lockout_secs", 0),
    ):
        add(name, status, diagnostic, budget=ATTEMPT_BUDGET | {field_name: value})
    add("channel-missing", 80, "channel configuration is required to reach the serving point", channel=None)
    # WIR-14 and MAN-8: rpc_addr is the one spelling of an IP literal and a nonzero port.
    for name, value in (("name", "localhost:8332"), ("host-name", "node0.vault.test:8332"), ("zero-port", "127.0.0.1:0"),
                        ("port-zeros", "127.0.0.1:08332"), ("octet-zeros", "127.0.0.01:8332"), ("no-port", "127.0.0.1"),
                        ("ipv6-uncompressed", "[fd00:0::9]:8332"), ("ipv6-uppercase", "[FD00::9]:8332"),
                        ("ipv6-zone", "[fe80::1%eth0]:8332"), ("ipv6-unbracketed", "fd00::9:8332"),
                        ("space", " 127.0.0.1:8332"), ("empty", "")):
        add(f"backend-address-{name}", 75, "invalid chain backend RPC socket address", rpc=backend | {"rpc_addr": value})
    for name, value in (("ipv6", "[fd00::9]:8332"), ("ipv6-loopback", "[::1]:65535"), ("ipv4", "10.25.0.9:1")):
        add(f"backend-address-{name}", 0, "", rpc=backend | {"rpc_addr": value})
    # WIR-1: a sealed integer is at most 2^53 - 1 here as in the manifest.
    for field_name in ("hot_window_secs", "refresh_min_interval_secs"):
        for value, outcome in ((2**53 - 1, (0, "")),
                               (2**53, (115, f"sealed public manifest refused: policy-range:{field_name}"))):
            add(f"{field_name.replace('_', '-')}-{value}", *outcome,
                full=config_text(*reseal_local(vault, {}, **{field_name: value})))
    # MAN-39: a destination 32 expressions deep parses, and a later rule of the sealed manifest refuses it.
    points = [public(secret(inventory)).hex() for _ in range(3)]
    for role, status, later in (("escape", 55, "independence:unranged-cosigner"),
                                ("allowlist", 56, "manifest-hash-mismatch")):
        for depth, outcome in ((32, (115, f"sealed public manifest refused: {later}")),
                               (33, (status, f"invalid {role} destination descriptor"))):
            deep = nested(depth, points)
            add(f"{role}-nested-{depth}", *outcome, top_values=top | (
                {"allowlist": [*top["allowlist"], deep]} if role == "allowlist" else
                {"escape_descriptor": deep, "allowlist": [deep]}))
    add("backend-missing", 74, "channel configuration requires a chain backend", rpc=None)
    add("coordinator-node", 115, "sealed public manifest refused: coordinator-role-collision", top_values=top | {"coordinator_auth_pubkey": signing})
    user_key = manifest["vault_descriptor"].split("pk(", 1)[1].split(")", 1)[0]
    add("coordinator-user", 115, "sealed public manifest refused: coordinator-role-collision", top_values=top | {"coordinator_auth_pubkey": user_key})
    add("node-count", 115, "sealed public manifest refused: template-claims-mismatch", peers=nodes[:-1])
    add("node-order", 115, "sealed public manifest refused: node-id:0", peers=[nodes[1], nodes[0], *nodes[2:]])
    add("listen-port", 83, "listen port must be nonzero", top_values=top | {"listen_port": 0})
    for name, status, diagnostic, field_name, value in (
        ("node-signing", 115, "sealed public manifest refused: node-signing-key:0", "signing_pubkey", nodes[1]["signing_pubkey"]),
        ("node-channel-key", 115, "sealed public manifest refused: node-channel-point:0", "channel_pubkey", "02" + "00" * 32),
        ("node-channel-coordinator", 115, "sealed public manifest refused: channel-coordinator:0", "channel_pubkey", top["coordinator_auth_pubkey"]),
        ("endpoint-empty", 115, "sealed public manifest refused: node-endpoint:0", "endpoints", []),
        ("endpoint-noncanonical", 115, "sealed public manifest refused: node-endpoint:0", "endpoints", ["127.0.0.1:019001"]),
        ("endpoint-zero-port", 115, "sealed public manifest refused: node-endpoint:0", "endpoints", ["127.0.0.1:0"]),
        ("endpoint-not-loopback", 115, "sealed public manifest refused: node-endpoint:0", "endpoints", ["127.0.0.2:19014"]),
        ("endpoint-shared", 115, "sealed public manifest refused: node-endpoint:1", "endpoints", nodes[1]["endpoints"]),
        ("endorsement-der", 115, "sealed public manifest refused: endorsement:der:0", "channel_endorsement", "00"),
        ("endorsement-wrong-signer", 115, "sealed public manifest refused: endorsement:verification:0", "channel_endorsement", nodes[1]["channel_endorsement"]),
    ):
        add(name, status, diagnostic, peers=[nodes[0] | {field_name: value}, *nodes[1:]])
    add("own-signing", 94, "local channel node id names a different signing key", local_signing=nodes[1]["signing_pubkey"])
    add("signing-membership", 113, "guardian signing public key is absent from the vault descriptor", local_signing=user_key)
    add("own-channel-key", 98, "derived local channel public key differs from the manifest", local_channel=nodes[1]["channel_pubkey"])
    add("coordinator-channel", 79, "coordinator public key equals local channel public key", local_channel=top["coordinator_auth_pubkey"])
    add("own-endpoint", 99, "local endpoints omit the listen port", top_values=top | {"listen_port": 19500})
    _, own, reordered, _ = reseal_local(vault, {"transport_endpoints": ["127.0.0.1:19500", *nodes[0]["endpoints"]]})
    add("own-first-endpoint", 100, "first local endpoint does not match the listen port",
        channel=own, peers=reordered)
    # The keys and the slot table that held a guardian's secrets in its file are refused by
    # name, whatever their value: the guardian holds its keys and PIN slots in memory.
    labelled = hash_secret(normal, secrets.token_bytes(16), 1, 32, 1, 32, Type.ID).decode()
    for key, value in (("node_key_salt", "11" * 16), ("node_key_ops", 1), ("node_key_mem_kib", 32),
                       ("pin_normal_hash", labelled), ("pin_duress_hash", labelled)):
        add(key.replace("_", "-"), 138, f"configuration holds the retired key {key}: the guardian keeps its "
            "keys and PIN slots in memory", top_values=top | {key: value})
    add("pin-slots-table", 138, "configuration holds the retired key pin_slots: the guardian keeps its keys "
        "and PIN slots in memory", top_values=top | {"pin_slots": slots})
    add("pin-slots-key", 138, "configuration holds the retired key pin_slots: the guardian keeps its keys "
        "and PIN slots in memory", full="pin_slots = []\n" + valid)
    # The order of the slots carries nothing: either order rules each PIN the same way.
    add("pin-slots-swapped", 0, "", held=slots[::-1], pins=probes)
    # The cost of a real ceremony, on both slots.
    passes, memory, lanes, version = PIN_COST
    real_slots = pin_slots(vault.pins, [PIN_COST] * 2, inventory)
    add("pin-slots-real-cost", 0, "", held=real_slots, pins=probes[:2], carrier=[version, passes, memory, lanes])
    # A role byte that unmasks to neither 0 nor 1 voids its PIN, though the verifier still matches.
    # The Normal slot then unmasks to 2 and the Duress slot to 0x81.
    flips = [0x02 if slot_reading(slot, normal)[0] else 0x80 for slot in slots]
    corrupt = [slot | {"role_mask": f"{int(slot['role_mask'], 16) ^ flip:02x}"} for slot, flip in zip(slots, flips)]
    add("pin-role-mask", 0, "", held=corrupt,
        pins=[{"pin": normal.hex(), "verdict": "invalid"}, {"pin": duress.hex(), "verdict": "invalid"}])
    # A PIN that matches both slots fails closed to Duress, whatever the two roles unmask to.
    # A ceremony refuses two equal PINs, so only slots built here can hold one PIN twice.
    for name, roles in (("pin-double-match", (0, 1)), ("pin-double-normal", (0, 0))):
        twin = [pin_slot(normal, role, cost, inventory) for role, cost in zip(roles, WEAK_PIN_COSTS, strict=True)]
        add(name, 0, "", held=twin,
            pins=[{"pin": normal.hex(), "verdict": "duress"}, {"pin": duress.hex(), "verdict": "invalid"}])
    main_destination = destination(inventory, FIXTURES["max_derivation_index"], testnet=False).descriptor
    add("escape-wrong-network", 58, "escape descriptor requires tpub, found xpub", top_values=top | {"escape_descriptor": main_destination})
    add("allowlist-wrong-network", 60, "allowlist descriptor requires tpub, found xpub", top_values=top | {"allowlist": [main_destination]})
    add("escape-wrong-main-network", 57, "escape descriptor requires xpub, found tpub", top_values=top | {"network": "bitcoin"})
    add("allowlist-wrong-main-network", 59, "allowlist descriptor requires xpub, found tpub", top_values=top | {
        "network": "bitcoin", "escape_descriptor": main_destination})
    main_hot = destination(inventory, FIXTURES["max_derivation_index"], testnet=False).descriptor
    stated, own, rows, _ = reseal_local(vault, {}, network="bitcoin", escape_descriptor=main_destination, hot_allowlist=[main_hot])
    mainnet = config_text(stated, own, rows, backend)
    add("mainnet", 0, "", full=mainnet)
    add("escape-operator-mainnet", 147, "escape operator is for test networks only", full=mainnet + operator)
    body = top["descriptor"].split("#", 1)[0]
    oversized_keys = sorted([peer["signing_pubkey"] for peer in nodes] +
                            [public(secret(inventory)).hex() for _ in range(12)])
    for name, status, diagnostic, altered in (
        ("descriptor-wsh", 25, "vault descriptor must be wsh", f"wpkh({user_key})"),
        ("descriptor-miniscript", 26, "vault descriptor must contain raw miniscript", f"wsh(sortedmulti(1,{signing}))"),
        ("descriptor-or", 27, "vault descriptor must use or_i", f"wsh(pk({signing}))"),
        ("descriptor-normal", 28, "invalid normal branch", body.replace("v:pk(", "v:pkh(", 1)),
        ("descriptor-recovery", 29, "invalid recovery branch", body.replace("v:older(", "v:after(", 1)),
        ("recovery-height", 30, "recovery timelock must be time-based", body.replace(str(RECOVERY_LOCK), "30375")),
        ("recovery-width", 31, "recovery timelock exceeds its field width", body.replace(str(RECOVERY_LOCK), "4259840")),
        ("recovery-multisig", 32, "recovery must be 2-of-3", body.replace("multi(2,", "multi(1,")),
        ("descriptor-key", 33, "invalid definite compressed vault key", body.replace(signing, "02" + "00" * 32)),
        ("descriptor-duplicate", 34, "duplicate vault key", body.replace(user_key, signing, 1)),
        ("federation-threshold", 35, "normal threshold must be at least two", body.replace("multi(3,", "multi(1,")),
        ("federation-size", 36, "normal federation size must be twice the threshold minus one", body.replace(f",{signing}", "", 1)),
        ("federation-limit", 37, "normal federation exceeds 15 nodes",
         body.replace("multi(3," + ",".join(peer["signing_pubkey"] for peer in nodes),
                      "multi(9," + ",".join(oversized_keys))),
        ("federation-order", 38, "vault node keys must be in canonical order", body.replace(
            signing + "," + nodes[1]["signing_pubkey"], nodes[1]["signing_pubkey"] + "," + signing, 1)),
    ):
        add(name, status, diagnostic, top_values=top | {"descriptor": checksum(altered)})
    (dirpath / "cases.json").write_text(dump(cases))
    return len(cases)


def interrupted_echo(node_test):
    """A signal that ends or stops the silenced read gives the terminal its echo back first."""
    def silenced(slave, child):
        until = monotonic() + 3
        while termios.tcgetattr(slave)[3] & termios.ECHO and child.poll() is None and monotonic() < until:
            sleep(0.005)
        return not termios.tcgetattr(slave)[3] & termios.ECHO

    guarded = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT, signal.SIGTSTP)

    def defaults():
        # A caller that ignores a signal hands that down, and the read leaves it ignored.
        for number in guarded:
            signal.signal(number, signal.SIG_DFL)

    for number in guarded:
        master, slave = pty.openpty()
        try:
            original = termios.tcgetattr(slave)
            with subprocess.Popen([node_test, "pin-check"], stdin=slave, stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL, preexec_fn=defaults) as child:
                try:
                    insist(silenced(slave, child), "terminal PIN echo was not suppressed")
                    child.send_signal(number)
                    if number == signal.SIGTSTP:
                        _, status = os.waitpid(child.pid, os.WUNTRACED)
                        insist(os.WIFSTOPPED(status), "the stop signal did not stop the read")
                        insist(termios.tcgetattr(slave) == original, "a stopped read kept the echo off")
                        child.send_signal(signal.SIGCONT)
                        insist(silenced(slave, child), "a continued read did not silence the terminal again")
                        child.send_signal(signal.SIGTERM)
                        number = signal.SIGTERM
                    insist(child.wait(timeout=3) == -number, "the interrupted read did not end by its signal")
                    insist(termios.tcgetattr(slave) == original, f"signal {int(number)} left the terminal echo off")
                finally:
                    if child.poll() is None:
                        child.kill()
        finally:
            os.close(master)
            os.close(slave)


def native_input_checks(node_test, root, evidence):
    """The ceremony's only prompt: two different PIN lines of 1 to 63 bytes, each read to its
    newline, with the terminal echo off. Nothing else is ever read from the operator."""
    refused = b"the ceremony needs two different PIN lines of 1 to 63 bytes\n"
    for sample, expected in (
        (b"1234\n5678\n", 0),
        (b"1234\r\n5678\r\n", 0),
        (b"1234\n5678\nextra\n", 0),
        (b"1234\n", 137),
        (b"1234\n1234\n", 137),
        (b"\n5678\n", 137),
        (b"1234\n5678", 0),
        (b"7" * 64 + b"\n5678\n", 137),
        (b"7" * 63 + b"\n" + b"8" * 63 + b"\n", 0),
    ):
        run = subprocess.run([node_test, "pin-check"], input=sample, capture_output=True, timeout=10)
        insist((run.returncode, run.stderr) == (expected, b"" if expected == 0 else refused),
               f"PIN input refusal differs for {len(sample)} bytes")
        insist(run.stdout == (b"PIN lines accepted\n" if expected == 0 else b""), "PIN input stdout differs")

    # A line that is too long is read to its end, so that the shell does not get the rest of a PIN.
    unread, typed = os.pipe()
    with open(unread, "rb") as left:
        os.write(typed, b"7" * 90 + b"\n5678\n")
        os.close(typed)
        run = subprocess.run([node_test, "pin-check"], stdin=left, capture_output=True, timeout=10)
        insist(run.returncode == 137 and left.read() == b"5678\n", "the rest of an over-long PIN line was left unread")

    master, slave = pty.openpty()
    try:
        original = termios.tcgetattr(slave)
        with subprocess.Popen([node_test, "pin-check"], stdin=slave, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as child:
            try:
                until = monotonic() + 3
                while termios.tcgetattr(slave)[3] & termios.ECHO and child.poll() is None and monotonic() < until:
                    sleep(0.005)
                insist(not termios.tcgetattr(slave)[3] & termios.ECHO, "terminal PIN echo was not suppressed")
                # Both lines typed at once: the second arrives before the first read returns.
                os.write(master, b"1234\n5678\n")
                out, err = child.communicate(timeout=3)
                insist((child.returncode, out, err) == (0, b"PIN lines accepted\n", b""),
                       "terminal PIN read differed")
                insist(termios.tcgetattr(slave) == original, "terminal mode was not restored")
                shown = b""
                while select.select([master], [], [], 0.2)[0]:
                    chunk = os.read(master, 4096)
                    if not chunk:
                        break
                    shown += chunk
                insist(b"1234" not in shown and b"5678" not in shown, "a PIN line typed ahead was echoed")
            finally:
                if child.poll() is None:
                    child.kill()
                termios.tcsetattr(slave, termios.TCSANOW, original)
    finally:
        os.close(master)
        os.close(slave)

    interrupted_echo(node_test)

    with ExitStack() as stack:
        durable_base = evidence
        if filesystem(evidence) in ("tmpfs", "ramfs"):
            # Keep the synthetic durable fixture separate from the volatile evidence.
            durable_base = Path(stack.enter_context(tempfile.TemporaryDirectory(dir=node_test.parent)))
        durable, volatile = durable_base / "storage-fixture.toml", root / "storage-fixture.toml"
        payload = "protocol_version = 4\n"
        for path in [durable, volatile]:
            write_private(path, payload)
        expected = f"configuration file read ({len(payload)} bytes)\n".encode()
        # The file carries the backend credential: one that its group or others may read or write
        # is refused before it is read, and the same file is read again once it is owner-only.
        for mode in (0o640, 0o604, 0o620, 0o602, 0o600):
            volatile.chmod(mode)
            run = subprocess.run([node_test, "storage-check", volatile], capture_output=True, timeout=10)
            refused = (101, b"", b"configuration file open or read failed\n")
            insist((run.returncode, run.stdout, run.stderr) == ((0, expected, b"") if mode == 0o600 else refused),
                   f"a configuration file with mode {mode:o} was not refused")
        # MAN-33: a configuration of 262144 bytes is read, and one byte more is not.
        for size, code, out in ((262144, 0, b"configuration file read (262144 bytes)\n"), (262145, 101, b"")):
            write_private(volatile, "#" * size)
            run = subprocess.run([node_test, "storage-check", volatile], capture_output=True, timeout=10)
            insist((run.returncode, run.stdout) == (code, out), f"a configuration of {size} bytes: exit {run.returncode}")
        write_private(volatile, payload)
        for path, extra, code, out, warning in (
            (volatile, [], 0, expected, b""),
            (durable, [], 102, b"", b"configuration filesystem must be tmpfs or ramfs\n"),
            (durable, ["--allow-durable-storage"], 0, expected, b"WARNING: configuration filesystem is not tmpfs or ramfs\n"),
        ):
            run = subprocess.run([node_test, "storage-check", path, *extra], capture_output=True, timeout=10)
            insist((run.returncode, run.stdout, run.stderr) == (code, out, warning), "storage check result differs")
    print("Native PIN prompt and storage checks: PASS")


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
                else:
                    native_input_checks(node_test, root, evidence)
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
