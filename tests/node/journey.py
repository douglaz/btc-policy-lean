"""Cumulative revision-5 3-of-5 regtest journey over the installed node, verifier and operator.

Runs as PID 1 of the private namespace that tests/node/journey.sh creates. Every
vault, configuration and chain lives on that namespace's tmpfs, so nothing
survives the run. Fresh 5-node vaults share one Bitcoin Core regtest:
A (Hot spend, Refresh, Duress with standalone Escape), B (below-floor Escape of
about 16 000 vB exported to `btc-policy-operator escape-wallet serve` on loopback,
which pays for it in a 1p1c package) and C (refused Duress freeze, then terminal
generation). A fourth, D, runs beside B: its Escape is below the floor too, and
leaves on Bitcoin Core's own verdict.

The installed node poisons only on an internal fault, which nothing outside the
process can cause, so the frozen heartbeat beside a poisoned latch is checked by
the s25-state fixture instead. Here the persisted Lockdown latch and the refused
restart on the same inode stand for terminal death.
"""
import argparse
import base64
from contextlib import ExitStack, contextmanager
from decimal import Decimal
import hmac
import http.client
import json
import math
import os
from pathlib import Path
import shutil
import signal
import socket
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import escape_operator
import heap
import kit
import lifecycle as l
from ceremony import insist

HOST = "127.0.0.1"
COIN = 100_000_000
# Node-local timing (MAN-7). Epsilon 0 puts T at most at the Hot fire time; the
# horizon sits below the slack, as an escape operator requires.
TIMING = {"hold_secs": 15, "combine_slack_secs": 30, "duress_delay_secs": 12, "epsilon_secs": 0,
          "delivery_horizon_secs": 5}
ENV = {"BTC_POLICY_ALLOW_WEAK_KDF": "1"}
STARTED = time.monotonic()


def log(message):
    print(f"[{time.monotonic() - STARTED:6.1f}s] {message}", flush=True)


def install_binaries(source):
    """Install into the private mount so the copies disappear with the processes."""
    # PID 1 must catch forwarded signals. Its exit kills even workers stuck in I/O.
    for sig in (signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, lambda signum, _: os._exit(128 + signum))
    target = Path("/dev/shm/bin")
    target.mkdir()
    for name in ("btc-policy-node", "btc-policy-verify", "btc-policy-operator"):
        if not (source / name).exists():
            continue
        shutil.copyfile(source / name, target / name)
        (target / name).chmod(0o755)
    return target


def until(check, seconds, what):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        if value := check():
            return value
        time.sleep(0.5)
    raise ValueError(f"timed out waiting for {what}")


class Core:
    """One regtest daemon. A 2 sat/vB relay floor leaves room for an Escape between
    the sealed 1 sat/vB floor and standalone relay."""

    network = "listen=0\n"

    def __init__(self, root, inventory, name="core"):
        self.path = root / name
        self.rpc = l.port()
        self.password = c.secret(inventory, 16).hex()
        self.auth = base64.b64encode(f"fixture:{self.password}".encode()).decode()
        self.backend = {"rpc_addr": f"{HOST}:{self.rpc}", "auth": self.auth}
        self.child = None

    def __call__(self, method, *params, wallet=""):
        client = http.client.HTTPConnection(HOST, self.rpc, timeout=60)
        try:
            client.request("POST", "/wallet/" + wallet if wallet else "/",
                           json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params},
                                      default=float),
                           {"Authorization": "Basic " + self.auth})
            reply = json.loads(client.getresponse().read(), parse_float=Decimal)
        finally:
            client.close()
        if reply.get("error"):
            raise RpcFailure(method, reply["error"])
        return reply["result"]

    def command(self):
        return [shutil.which("bitcoind"), f"-datadir={self.path}", "-nosettings"]

    def start(self):
        if not self.path.exists():
            self.path.mkdir(mode=0o700)
            c.write_private(self.path / "bitcoin.conf", (
                f"regtest=1\nrpcuser=fixture\nrpcpassword={self.password}\ntxindex=1\ndnsseed=0\ndebug=rpc\n"
                "fixedseeds=0\nminrelaytxfee=0.00002\nfallbackfee=0.0002\n"
                f"[regtest]\nrpcbind={HOST}\nrpcallowip={HOST}\nrpcport={self.rpc}\n{self.network}"))
        self.child = subprocess.Popen(self.command(), cwd=self.path, env={}, stdout=subprocess.DEVNULL,
                                      stderr=subprocess.DEVNULL)
        until(lambda: self.ready(self.child), 30, "regtest RPC")

    def stop(self, kill=False):
        """Stop the daemon; `kill` is an abrupt outage."""
        child, self.child = self.child, None
        if kill:
            insist(child is not None and child.poll() is None, "bitcoind was already down before SIGKILL")
        if child is None or child.poll() is not None:
            return
        child.kill() if kill else child.terminate()
        try:
            child.wait(timeout=30)
        except subprocess.TimeoutExpired:
            child.kill()
            child.wait()
            raise
        if kill:
            insist(child.returncode == -signal.SIGKILL, "bitcoind did not exit from SIGKILL")

    @property
    def up(self):
        return self.child is not None

    def rate(self):
        """The rate in sat/vB that a plan made now pays (OPR-36)."""
        pool = self("getmempoolinfo")
        floors = [pool[name] for name in ("mempoolminfee", "minrelaytxfee", "incrementalrelayfee")]
        return math.ceil(max(*floors, self("estimatesmartfee", 6, "CONSERVATIVE").get("feerate", 0)) * COIN / 1000)

    def miner(self):
        self("createwallet", "miner")
        self.address = self("getnewaddress", wallet="miner")
        self.mine(101)
        log(subprocess.check_output([shutil.which("bitcoind"), f"-datadir={self.path}", "-version"], env={}, text=True).splitlines()[0])

    @contextmanager
    def running(self):
        try:
            self.start()
            self.miner()
            yield self
            insist(self.child.poll() is None, "bitcoind exited during the journey")
        finally:
            self.stop()

    def ready(self, child):
        insist(child.poll() is None, "bitcoind exited")
        try:
            return self("getindexinfo", "txindex").get("txindex", {}).get("synced", False)
        except (ConnectionRefusedError, ConnectionResetError, BrokenPipeError):
            return False  # The last is a forwarder that found no daemon behind it yet.
        except RpcFailure as error:
            if error.code != -28:
                raise
            return False

    def mine(self, count=1, relay=True):
        return self("generatetoaddress", count, self.address)

    def fund(self, vault, amount):
        address = self("deriveaddresses", vault.manifest["vault_descriptor"])[0]
        txid = self("sendtoaddress", address, Decimal(amount) / COIN, wallet="miner")
        script = vault_script(vault).hex()
        vout = next(o["n"] for o in self("getrawtransaction", txid, True)["vout"]
                    if o["scriptPubKey"]["hex"] == script)
        return (txid, vout, amount)

    def fund_many(self, vault, amounts):
        """One transaction that pays the vault address each amount: `sendmany` takes an address once."""
        script = vault_script(vault)
        raw = (l.le(2, 4) + b"\x00" + l.compact(len(amounts)) + b"".join(l.txout(a, script) for a in amounts) +
               l.le(0, 4)).hex()
        funded = self("fundrawtransaction", raw, {}, False, wallet="miner")["hex"]
        txid = self("sendrawtransaction", self("signrawtransactionwithwallet", funded, wallet="miner")["hex"])
        coins = [(txid, o["n"], int(o["value"] * COIN)) for o in self("getrawtransaction", txid, True)["vout"]
                 if o["scriptPubKey"]["hex"] == script.hex()]
        insist(sorted(coin[2] for coin in coins) == sorted(amounts), "the vault was not funded as asked")
        return coins

    def asked(self, method):
        """How often `method` was called: the daemon's RPC log names each one, also when it refuses the call."""
        return (self.path / "regtest" / "debug.log").read_text(errors="replace").count(f"method={method} ")

    def confirmed(self, txid):
        return self("getrawtransaction", txid, True).get("confirmations", 0) > 0

    def known(self, txid):
        """Whether the transaction is in the mempool or in a block."""
        try:
            return bool(self("getrawtransaction", txid))
        except RpcFailure as error:
            if error.code != -5:
                raise
            return False

    def pool(self):
        return set(self("getrawmempool"))

    def entered(self, txid):
        return self("getmempoolentry", txid)["time"]


class RpcFailure(ValueError):
    def __init__(self, method, error):
        self.code = error["code"]
        super().__init__(f"RPC {method} failed: {error['message']}")


def vault_script(vault):
    return b"\x00\x20" + c.sha256(l.witness(vault))


def wpkh(destination):
    return b"\x00\x14" + c.hash160(destination.points[1])


def unsigned(vault, coins, outputs, sequence=0xFFFFFFFD):
    """A version-2 transaction spending vault coins, and each input's BIP143 SIGHASH_ALL digest."""
    ws = l.witness(vault)
    sequence = l.le(sequence, 4)
    prevs = [bytes.fromhex(txid)[::-1] + l.le(n, 4) for txid, n, _ in coins]
    outs = b"".join(outputs)
    tx = (l.le(2, 4) + bytes([len(coins)]) + b"".join(p + b"\x00" + sequence for p in prevs) +
          bytes([len(outputs)]) + outs + l.le(0, 4))
    return tx, [l.hash256(l.le(2, 4) + l.hash256(b"".join(prevs)) + l.hash256(sequence * len(coins)) + prev +
                          l.blob(ws) + l.le(value, 8) + sequence + l.hash256(outs) + l.le(0, 4) + l.le(1, 4))
                for prev, (_, _, value) in zip(prevs, coins)]


def psbt(vault, coins, outputs):
    """A version-2 PSBT with the user's SIGHASH_ALL signature on every input. Returns it and its txid."""
    ws = l.witness(vault)
    tx, digests = unsigned(vault, coins, outputs)
    maps = []
    for (_, _, value), digest in zip(coins, digests):
        signature = l.low_s(vault.user, digest) + b"\x01"
        maps.append(l.psbt_map([(b"\x01", l.txout(value, vault_script(vault))), (b"\x03", l.le(1, 4)),
                                (b"\x05", ws), (b"\x02" + c.public(vault.user), signature)]))
    encoded = base64.b64encode(b"psbt\xff" + l.psbt_map([(b"\x00", tx)]) + b"".join(maps) +
                               b"\x00" * len(outputs)).decode()
    return encoded, l.hash256(tx)[::-1].hex()


def psbt_fields(raw):
    """One PSBT map from the start of `raw`, and what follows it."""
    found = {}
    while raw[0]:
        parts = []
        for _ in range(2):
            width = {0xFD: 2, 0xFE: 4}.get(raw[0], 0)
            length = int.from_bytes(raw[1:1 + width], "little") if width else raw[0]
            parts.append(raw[1 + width:1 + width + length])
            raw = raw[1 + width + length:]
        found[parts[0]] = parts[1]
    return found, raw[1:]


def psbt_maps(text):
    """The global map, the maps of the inputs and those of the outputs."""
    top, raw = psbt_fields(base64.b64decode(text)[5:])
    maps = []
    while raw:
        row, raw = psbt_fields(raw)
        maps.append(row)
    return top, maps[:top[b"\0"][4]], maps[top[b"\0"][4]:]


def psbt_text(top, inputs, outputs):
    return base64.b64encode(b"psbt\xff" + b"".join(l.psbt_map(row.items()) for row in (top, *inputs, *outputs))).decode()


def with_hints(text, hints, *marked):
    """`OPR-94`: the packet with the derivation field of each key of `hints` in every input, and in the outputs
    at the positions `marked`."""
    top, inputs, outputs = psbt_maps(text)
    for row, kind in [(row, b"\x06") for row in inputs] + [(outputs[index], b"\x02") for index in marked]:
        row.update({kind + key: value for key, value in hints.items()})
    return psbt_text(top, inputs, outputs)


def pair(vault, coin, hot_amount, escape_fee, hot_fee=5000, rest=()):
    """A Spend of one vault coin and those of `rest` to the Hot allowlist with vault change, and its Escape."""
    coins = [coin, *rest]
    total = sum(coin[2] for coin in coins)
    spend, hot = psbt(vault, coins, [l.txout(hot_amount, wpkh(vault.destinations[1])),
                                     l.txout(total - hot_amount - hot_fee, vault_script(vault))])
    escape, escape_txid = psbt(vault, coins, [l.txout(total - escape_fee, wpkh(vault.destinations[0]))])
    return {"primary": spend, "escape": escape}, hot, escape_txid


def sign(port, body):
    status, answer = l.request(port, "POST", "/sign", body, {"Content-Type": "text/plain"})
    end = time.monotonic() + 60
    while status in (408, 429) and time.monotonic() < end:
        # API-4: the node goes on with a request that outlived the handler's deadline, and holds its permit. The
        # same request again gets its answer. A busy machine needs this for a request of many inputs.
        time.sleep(1)
        status, answer = l.request(port, "POST", "/sign", body, {"Content-Type": "text/plain"})
    insist(status == 200, f"/sign HTTP status {status}")
    return json.loads(answer)


def accepted(port, body, hold):
    reply = sign(port, body)
    row = reply.get("accepted")
    insist(row is not None and set(row) == {"commitment_id", "first_seen", "remaining_secs"},
           f"request was not accepted: {reply.get('refusal')}")
    # Gate 27 sets fireAt = nowEff + hold at registration, after admission set first_seen.
    insist(row["remaining_secs"] >= hold and row["first_seen"] + row["remaining_secs"] - hold <= time.time(),
           "accepted reply hold differs")
    return row


def refused(port, body, code, check=None):
    refusal = sign(port, body).get("refusal", {})
    insist(refusal.get("code") == code and check in (None, refusal.get("check")),
           f"expected {code}, got {refusal.get('code')} {refusal.get('check')}")
    return refusal


def health(ports, locked, wallet=None):
    rows = [l.read_surface(port, "/healthz") for port in ports]
    for row in rows:
        l.check_health(row, locked, wallet=wallet)
    return rows


def wallet_serving(ports, expected, seconds=60):
    """Waits until each node's `vault_wallet_serving` is its entry of `expected` (`WTC-6`)."""
    until(lambda: [l.read_surface(port, "/healthz")["vault_wallet_serving"] for port in ports] == expected,
          seconds, f"vault_wallet_serving {expected}")


def settled(health):
    """Whether a fresh node's start has ended. Until then its wallet flag and cache state still change."""
    return health["vault_wallet_serving"] and health["vault_chain_sync"]["state"] == "ready"


def scans(core):
    """The cold scans `core` has answered: its RPC log names each method it ran."""
    text = (core.path / "regtest" / "debug.log").read_text(errors="replace")
    return text.count("method=scantxoutset ")


def prefix(vault, row, events, probe, cutoff):
    """Sample the same operations on the Normal and Duress paths."""
    ports = vault.ports
    pending = []
    for port, before in zip(ports, events, strict=True):
        visible = l.read_surface(port, "/pending")
        insist(visible == {"pending": [row["commitment_id"]]}, "pending surface differs")
        pending.append(len(visible["pending"]))
        insist(l.read_surface(port, "/events?since=0") == before, "events surface differs")
    live = [{key: value for key, value in node.items() if key != "last_deadline_tick"}
            for node in health(ports, False)]
    refusals = [refused(port, vault.request("refresh", primary=probe), "REFRESH_SUBORDINATED",
                        "refresh_subordination") for port in ports]
    insist(time.time() < cutoff, "silent prefix sample crossed its cutoff")
    return (set(row), pending, live, refusals)


class Vault:
    """Five guardian processes and the vault they seal. The guardian spawned k-th runs where
    `wrap(k)` puts it and serves beside `backends[k]`; its node id follows its key."""
    # A subclass may set other timing, and leave the keys in `unset` to the node's defaults.
    timing = TIMING
    unset = ()
    # Spawn indexes whose guardians run on keys the test holds, for a test that signs as them.
    held = ()
    limits = ()
    env = ENV
    flags = ("--allow-weak-kdf",)

    def wrap(self, spawned):
        return list

    def __init__(self, name, root, backends, inventory, operator=None, *, binary, **create):
        folder = root / name
        folder.mkdir()
        self.folder, self.binary = folder, binary
        listen = []
        while len(listen) < 5:
            candidate = l.port()
            listen += [candidate] if candidate not in listen else []
        spawn = l.guardians(folder, binary, inventory, held=self.held, env=self.env, wrap=self.wrap,
                            flags=self.flags, limits=self.limits)
        self.v = c.create(folder, inventory, backends=backends, listen_ports=listen, refresh_interval=60,
                          spawn=spawn, **create)
        # Node i is the guardian spawned spawned[i]-th; the test holds the keys of nodes `held_nodes`.
        self.spawned = [member.spawn_index for member in self.v.members]
        self.held_nodes = [i for i, member in enumerate(self.v.members) if hasattr(member, "scalar")]
        for index, (top, local, peers, backend) in enumerate(self.v.configs):
            written = {key: value for key, value in self.timing.items() if key not in self.unset}
            keys, tables = self.local(index, top)
            text = c.config_text(top | written | keys, local, peers, backend) + tables
            if operator is not None and index == 0:
                text += operator.table
            c.write_private(self.v.sealed / f"node-{index}.toml", text)
        self.endorse()
        # Node i listens on its own sealed endpoint; the ceremony numbers nodes by signing key.
        self.ports = [int(node["transport_endpoints"][0].rsplit(":", 1)[1]) for node in self.v.manifest["nodes"]]

    def local(self, index, top):
        """More node-local configuration for node `index`: top-level keys, then tables."""
        return {}, ""

    def request(self, kind, pin=None, **fields):
        if kind == "spend":
            fields["pin"] = self.v.pins[1 if pin == "duress" else 0]
        return l.signed(self.v, kind, **fields)

    def node(self, spawned):
        """The node id of the guardian spawned `spawned`-th."""
        return self.spawned.index(spawned)

    def guardian(self, name, index, pins=None):
        """A new guardian process on the host of node `index`: a new key, not a member's."""
        return l.Guardian(self.binary, self.folder / name, pins or self.v.pins, env=self.env,
                          wrap=self.wrap(self.spawned[index]), flags=self.flags)

    def endorse(self):
        """Each guardian endorses the template of its written configuration: it starts only on its last one."""
        for index, member in enumerate(self.v.members):
            member.endorse(None, None, c.template_of((self.v.sealed / f"node-{index}.toml").read_text()))

    @contextmanager
    def nodes(self, binary, cwd, deadline=30):
        """Starts each member on its sealed configuration. The guardians end with the block."""
        with ExitStack() as stack:
            children = []
            for i, path, member, expected in c.startups(self.v):
                stack.enter_context(member)
                member.start(path)
                insist(b"".join(member.line(deadline) for _ in expected.splitlines()) == expected,
                       f"node {i} startup")
                children.append(member)
            yield children


class Patient(Vault):
    """A vault whose Escape may leave late: a busy machine needs the time for an Escape of many inputs. What waits
    for such an Escape ends as soon as it leaves."""
    timing = TIMING | {"combine_slack_secs": 180}


class Operator(escape_operator.Operator):
    """The escape wallet one vault's node 0 is configured for. Off loopback it serves TLS 1.3
    under `identity`, whose key the node pins."""

    def __init__(self, inventory, host=HOST, identity=None, port=0):
        super().__init__(c.secret(inventory, 32), host=host, port=port,
                         tls=identity and identity.context(server=True))
        self.table = (f'\n[escape_operator]\nendpoint = "{host}:{self.server_port}"\n'
                      f'credential_hex = "{self.credential.hex()}"\nrecipient = 1\n')
        if identity is not None:
            self.table += f'tls_pubkey_hex = "{identity.public.hex()}"\n'


def deposit_address(vault, core, operator):
    """`receive` gives the address that Bitcoin Core derives from the sealed descriptor (OPR-57)."""
    shown = subprocess.run([operator, "receive", "--sealed", vault.v.sealed], env={}, capture_output=True, text=True, timeout=60)
    address, = core("deriveaddresses", (vault.v.sealed / "descriptor.txt").read_text().strip())
    insist((shown.returncode, shown.stdout) == (0, address + "\n"), f"the deposit address is not Bitcoin Core's: {shown} {address}")
    log(f"receive: {address}, as Bitcoin Core derives it")


def ceremony_checks(vault, binary, verifier, cwd):
    result = subprocess.run([verifier, "verify", vault.v.sealed], env={}, cwd=cwd, capture_output=True, timeout=60)
    insist(result.returncode == 0, "btc-policy-verify refused the sealed revision-5 set")
    four = vault.v.sealed / "revision-4.toml"
    text = (vault.v.sealed / "node-0.toml").read_text()
    insist(text.count("protocol_version = 5\n") == 1, "configuration revision line")
    c.write_private(four, text.replace("protocol_version = 5\n", "protocol_version = 4\n"))
    # A refused start leaves the guardian waiting for its next request.
    member = vault.v.members[0]
    refused_four = member.call("--start", four, expect=None)
    insist((refused_four.returncode, refused_four.stderr) ==
           (17, b"unsupported protocol version (expected 5)\n"), "revision-4 configuration was not refused")
    four.unlink()
    # A read credential that repeats the coordinator's key stops the start. Only a routable
    # manifest takes a read credential. A PIN line is at most 63 bytes, so no PIN the guardian
    # holds can be a 64-character read credential.
    top = vault.v.configs[0][0]
    wide = c.reseal_local(vault.v, {}, [[f"10.25.0.{index + 1}:{top['listen_port']}"] for index in range(5)])
    reused = vault.v.sealed / "read-credential.toml"
    c.write_private(reused, c.config_text(*wide) + f'\n[read_auth]\nbearer_hex = "{vault.v.coordinator.hex()}"\n')
    refused_reuse = member.call("--start", reused, expect=None)
    insist((refused_reuse.returncode, refused_reuse.stderr) ==
           (127, b"read credential repeats a key, a PIN, a PIN digest or another credential\n"),
           "a read credential that repeats the coordinator key was not refused")
    insist(member.process.poll() is None, "a refused start ended the guardian")
    reused.unlink()
    vault.endorse()
    log("ceremony: btc-policy-verify accepted the sealed set; the guardian refused revision 4 with status 17 "
        "and a read credential that repeats the coordinator key with status 127, and stayed")


def witness_quorum(core, txid, vault):
    """The finalized normal branch: empty, three node signatures, user, selector, script."""
    inputs = core("getrawtransaction", txid, True)["vin"]
    insist(inputs, "finalized transaction has no inputs")
    for vin in inputs:
        stack = vin["txinwitness"]
        insist(len(stack) == 7 and stack[0] == "" and stack[5] == "01" and
               stack[6] == l.witness(vault.v).hex() and len(set(stack[1:4])) == 3
               and all(len(signature) > 2 and signature.endswith("01") for signature in stack[1:5]),
               "finalized witness is not a 3-of-5 normal branch")


def hot_spend(vault, core, deposit, refresh_coin):
    """Normal Hot spend through the Hold, with a subordinated Refresh while it pends."""
    ports, hold = vault.ports, vault.timing["hold_secs"]
    spend, hot_txid, _ = pair(vault.v, deposit, 30_000_000, 4000)
    events = [l.read_surface(port, "/events?since=0") for port in ports]
    row = accepted(ports[0], vault.request("spend", **spend), hold)
    commit = row["commitment_id"]
    until(lambda: all(l.read_surface(p, "/pending") == {"pending": [commit]} for p in ports), 10,
          "the Hot commitment on every /pending")
    # Each node registered the Hot by now, so no node's fire time is later than this.
    latest_fire = int(time.time()) + hold
    probe, _ = psbt(vault.v, [refresh_coin], [l.txout(refresh_coin[2] - 5000, vault_script(vault.v))])
    normal = prefix(vault, row, events, probe, row["first_seen"] + hold)
    before = health(ports, False)
    log(f"hot: accepted {commit[:16]}, pending on 5 nodes, Refresh subordinated")
    hot_release(vault, core, row, hot_txid, ports)
    insist(all(a["last_deadline_tick"] <= b["last_deadline_tick"] for a, b in zip(before, health(ports, False))),
           "heartbeat moved backwards")
    return (hot_txid, 1, deposit[2] - 30_000_000 - 5000), latest_fire, normal


def hot_release(vault, core, row, hot_txid, ports):
    """Nothing leaves before the Hold; then a 3-of-5 broadcast is mined and /pending clears on `ports`."""
    hold = vault.timing["hold_secs"]
    insist(hot_txid not in core.pool(), "Hot spend left before its Hold")
    until(lambda: hot_txid in core.pool(), hold + 20, "the Hot broadcast")
    insist(core.entered(hot_txid) >= row["first_seen"] + hold, "Hot broadcast before Hold maturity")
    core.mine()
    insist(core.confirmed(hot_txid), "Hot spend not confirmed")
    witness_quorum(core, hot_txid, vault)
    until(lambda: all(l.read_surface(p, "/pending") == {"pending": []} for p in ports), 30, "/pending to clear")
    log(f"hot: {hot_txid[:16]} held, then broadcast and mined with a 3-of-5 witness; /pending cleared")


def refresh(vault, core, coins):
    """A mature, non-conflicting PIN-less Refresh consolidates the vault at zero Hot charge."""
    stamp = int(time.time())
    core("setmocktime", stamp + 600)
    core.mine(11)
    core("setmocktime", 0)
    total = sum(value for _, _, value in coins)
    body, txid = psbt(vault.v, coins, [l.txout(total - 10000, vault_script(vault.v))])
    row = accepted(vault.ports[2], vault.request("refresh", primary=body), 0)

    def released():
        insist(all(l.read_surface(p, "/pending") == {"pending": []} for p in vault.ports),
               "Refresh entered /pending before confirmation")
        return txid in core.pool()

    limit = vault.timing["hold_secs"] // 2
    until(released, limit, "the Refresh broadcast without a Hold")
    insist(core.entered(txid) <= row["first_seen"] + row["remaining_secs"] + limit,
           "Refresh reached a mempool too late for a Hold-free release")
    core.mine()
    insist(core.confirmed(txid), "Refresh not confirmed")
    witness_quorum(core, txid, vault)
    insist(all(l.read_surface(p, "/pending") == {"pending": []} for p in vault.ports), "Refresh entered /pending")
    log(f"refresh: {row['commitment_id'][:16]} matured after 600 s of chain time, opened with no Hold, mined")
    return (txid, 0, total - 10000)


def duress_escape(vault, core, coin, latest_fire, normal, margin=3):
    """Paired Duress: silent until `margin` seconds before T. Returns T and the pair's txids."""
    ports, hold = vault.ports, vault.timing["hold_secs"]
    # A settled Hot a node did not broadcast caps T (DUR-13) until that node's window closes;
    # past every node's window, T is the Duress delay.
    closed = latest_fire + vault.timing["combine_slack_secs"] + 1
    time.sleep(max(0, closed - time.time()))
    events = [l.read_surface(port, "/events?since=0") for port in ports]
    spend, hot_txid, escape_txid = pair(vault.v, coin, 10_000_000, 4000)
    row = accepted(ports[3], vault.request("spend", "duress", **spend), hold)
    deadline = row["first_seen"] + vault.timing["duress_delay_secs"]
    until(lambda: all(l.read_surface(p, "/pending") == {"pending": [row["commitment_id"]]} for p in ports),
          8, "the Duress commitment on every /pending")
    probe, _ = psbt(vault.v, [coin], [l.txout(coin[2] - 5000, vault_script(vault.v))])
    passes = 0
    while time.time() < deadline - margin:
        insist(prefix(vault, row, events, probe, deadline) == normal,
               "Duress surfaces differ from the Normal prefix")
        insist(not {hot_txid, escape_txid} & core.pool(), "egress before T")
        passes += 1
        time.sleep(1)
    insist(passes > 0, "silent prefix checks ran late")
    log(f"duress: /pending, /events, /healthz and /sign matched the Normal prefix on 5 nodes ({passes} passes)")
    return deadline, hot_txid, escape_txid


def wait_lockdown(ports, deadline):
    """Allow one scheduler tick and polling time after T."""
    end = deadline + 3

    def latched():
        locked = [l.read_surface(port, "/healthz")["locked_down"] for port in ports]
        insist(time.time() >= deadline or not any(locked), "Lockdown before T")
        return all(locked)

    until(latched, end - time.time(), "Lockdown on every node")
    insist(time.time() <= end, "Lockdown observed after T + 3 s")
    health(ports, True)


def lockdown_escape(vault, core, coin, deadline, hot_txid, escape_txid, held=False):
    """Lockdown and FRAUD_SUSPECTED on every node at T, then the standalone Escape inside the window.
    With `held`, Bitcoin Core refuses it for its fee at first, by a `prioritisetransaction` delta,
    though the signed fee meets the requirement: until the delta is gone no node sends it (`DUR-37`)."""
    ports = vault.ports
    if held:
        core("prioritisetransaction", escape_txid, 0, -3900)
        asked, sent = core.asked("testmempoolaccept"), core.asked("sendrawtransaction")
    wait_lockdown(ports, deadline)
    fresh, _, _ = pair(vault.v, coin, 1_000_000, 4000)
    for port in ports:
        refused(port, vault.request("spend", **fresh), "FRAUD_SUSPECTED", "lockdown")
    if held:
        # Nothing else is due now, so any send is this Escape's. Bitcoin Core would refuse that one too, so the
        # mempool shows nothing.
        until(lambda: core.asked("testmempoolaccept") >= asked + 3, 15, "the nodes to ask for the held Escape's verdict")
        insist(core.asked("sendrawtransaction") == sent, "an Escape was sent against Bitcoin Core's verdict")
        core("prioritisetransaction", escape_txid, 0, 3900)
    until(lambda: escape_txid in core.pool(), vault.timing["combine_slack_secs"], "the standalone Escape")
    insist(deadline <= core.entered(escape_txid) <= deadline + vault.timing["combine_slack_secs"],
           "Escape outside its window")
    insist(hot_txid not in core.pool(), "the Duress Hot entered a mempool")
    core.mine()
    insist(core.confirmed(escape_txid) and hot_txid not in core.pool(), "Escape not confirmed alone")
    witness_quorum(core, escape_txid, vault)
    log(f"duress: Lockdown, FRAUD_SUSPECTED on 5 nodes, Escape {escape_txid[:16]} broadcast and mined")


def low_fee(inputs):
    """The fee of a below-standalone-floor Escape. One output bounds the size by 41 + 150 vB for each
    input below and by 41 + 198 vB above: this fee meets the 1 sat/vB floor at the upper bound and falls
    below 2 sat/vB standalone relay at the lower bound."""
    return 50 + 250 * inputs


def below_floor(vault, coin, *rest):
    """Return the accepted row, T and Escape txid for a below-standalone-floor Duress pair."""
    spend, _, escape_txid = pair(vault.v, coin, 10_000_000, low_fee(1 + len(rest)), rest=rest)
    row = accepted(vault.ports[1], vault.request("spend", "duress", **spend), vault.timing["hold_secs"])
    return row, row["first_seen"] + vault.timing["duress_delay_secs"], escape_txid


def exported(vault, core, operator, coin, deadline, escape_txid):
    """The first parent the operator took: inside its window, exact, and below standalone relay."""
    def exports():
        if operator.errors:
            raise ValueError("escape operator failed") from operator.errors[0]
        return operator.parents[:1]

    timing = vault.timing
    received, parent = until(exports, timing["duress_delay_secs"] + timing["combine_slack_secs"],
                             "the exported parent")[0]
    insist(deadline + timing["delivery_horizon_secs"] < int(received) <= deadline + timing["combine_slack_secs"],
           "parent export outside its delivery window")
    insist(all(deadline + timing["delivery_horizon_secs"] < int(stamp) and request["txid"] == escape_txid
               for stamp, request in operator.sessions), "the escape operator was contacted before the horizon")
    health(vault.ports, True)
    insist(parent["txid"] == escape_txid and parent["fee"] == 300 and
           parent["wallet_id"] == vault.v.manifest["wallet_id"], "exported parent identity differs")
    accept = core("testmempoolaccept", [parent["hex"]])[0]
    insist(accept["txid"] == escape_txid and accept["allowed"] is False and
           accept["reject-reason"] == "min relay fee not met", "parent was not below standalone relay")
    (_, amount), = parent["outputs"]
    insist(amount == coin[2] - 300, "exported output amount")
    return parent


def child(core, vault, parent, fee):
    """The escape wallet's child of the exported parent, paying `fee`."""
    (index, amount), = parent["outputs"]
    destination = vault.v.destinations[0]
    wif = c.base58check(b"\xef" + destination.scalars[1] + b"\x01")
    raw = core("createrawtransaction", [{"txid": parent["txid"], "vout": index}],
               {core.address: Decimal(amount - fee) / COIN})
    prevout = [{"txid": parent["txid"], "vout": index, "scriptPubKey": wpkh(destination).hex(),
                "amount": Decimal(amount) / COIN}]
    signed = core("signrawtransactionwithkey", raw, [wif], prevout)
    insist(signed["complete"], "child signing")
    return signed["hex"], core("decoderawtransaction", signed["hex"])["txid"]


def submit_package(vault, core, parent, child_hex, child_txid):
    """One 1p1c submitpackage, both per-transaction results checked, then mined."""
    package = core("submitpackage", [parent["hex"], child_hex])
    results = list(package["tx-results"].values())
    insist(package["package_msg"] == "success" and len(results) == 2 and
           {row["txid"] for row in results if "error" not in row} == {parent["txid"], child_txid},
           "package was not accepted per transaction")
    # Peers keep minrelaytxfee for a non-TRUC parent, so the package is mined where it was submitted.
    core.mine(relay=False)
    insist(core.confirmed(parent["txid"]) and core.confirmed(child_txid), "package not confirmed")
    witness_quorum(core, parent["txid"], vault)
    log(f"cpfp: parent {parent['txid'][:16]} exported past T + horizon, package with child mined")


def cpfp_export(vault, core, operator, coin):
    """A below-floor Escape goes to the escape operator, which pays for it in one package."""
    _, deadline, escape_txid = below_floor(vault, coin)
    parent = exported(vault, core, operator, coin, deadline, escape_txid)
    submit_package(vault, core, parent, *child(core, vault, parent, 20000))


class EscapeWallet:
    """The escape wallet of one vault: `btc-policy-operator escape-wallet serve` on loopback,
    over a Core wallet that holds the escape keys."""

    def __init__(self, inventory, root, core):
        self.folder, self.port, self.credential = root / "escape-wallet", l.port(), c.secret(inventory, 32)
        self.folder.mkdir(mode=0o700)
        c.write_private(self.folder / "credential.hex", self.credential.hex() + "\n")
        c.write_private(self.folder / "core.auth", f"fixture:{core.password}\n")
        self.table = (f'\n[escape_operator]\nendpoint = "{HOST}:{self.port}"\n'
                      f'credential_hex = "{self.credential.hex()}"\nrecipient = 1\n')

    @contextmanager
    def serving(self, operator, vault, core):
        kit.escape_keys(core, "escape", vault.v.destinations[0])
        # The wallet's sealed set holds the template's placeholder where node 0's file holds the
        # credential, as a sealed set does, so the credential reaches the wallet from its file alone.
        sealed = self.folder / "sealed"
        shutil.copytree(vault.v.sealed, sealed)
        template = (sealed / "node-0.toml").read_text()
        insist(template.count(self.credential.hex()) == 1, "node 0's file states the credential once")
        (sealed / "node-0.toml").write_text(template.replace(
            self.credential.hex(), "REPLACE-ON-THE-GUARDIAN:64-hex-shared-with-the-escape-wallet"))
        child = l.Node([operator, "escape-wallet", "serve", "--sealed", sealed, "--credential",
                        self.folder / "credential.hex", "--core", f"{HOST}:{core.rpc}", "--core-auth",
                        self.folder / "core.auth", "--wallet", "escape", "--package-feerate", "110",
                        "--max-child-fee", "2500000"], self.folder)
        try:
            insist(json.loads(child.line()) == {"event": "serving", "endpoint": f"{HOST}:{self.port}",
                                                "tls": False, "recipient": 1}, "the escape wallet's first line")
            # The credential is held as bytes. Its file's hex text is read into no buffer left unwiped.
            found, _ = heap.scan(child.process.pid, {"credential": [self.credential],
                                                     "credential text": [self.credential.hex().encode()]})
            insist(found == {"credential"}, f"escape-wallet serve heap after startup: {sorted(found)}")
            yield child
        finally:
            child.kill()


def cpfp_package(vault, core, listener, coins):
    """A below-floor Escape of many coins goes to `escape-wallet serve`, which pays for it in one package.
    The child lifts so large a parent that its own feerate passes Bitcoin Core's default `maxfeerate`."""
    _, deadline, escape_txid = below_floor(vault, *coins)
    timing = vault.timing
    horizon = deadline + timing["delivery_horizon_secs"]
    end = time.time() + timing["duress_delay_secs"] + timing["combine_slack_secs"] + 10
    while True:
        # A release pass may open a session and not export. None comes before the horizon.
        event = json.loads(listener.line(max(1, end - time.time())))
        insist(event["at"] > horizon and (event == {"event": "session", "at": event["at"], "exported": False} or
                                          event["event"] == "package" and event["parent"] == escape_txid), f"the escape wallet was contacted before the horizon, or for another parent: {event}")
        if event["event"] == "package":
            break
    entry = core("getmempoolentry", escape_txid)
    insist(horizon < entry["time"] <= deadline + timing["combine_slack_secs"],
           "the escape wallet took the parent outside its delivery window")
    insist(entry["fees"]["base"] * COIN == low_fee(len(coins)) < 2 * entry["vsize"],
           "the packaged parent was not below standalone relay")
    insist({escape_txid, event["child"]} <= core.pool() and entry["spentby"] == [event["child"]],
           "the escape wallet's package was not accepted per transaction")
    child = core("getmempoolentry", event["child"])
    child_fee = int(child["fees"]["base"] * COIN)
    insist(entry["vsize"] >= 15_000 and child_fee > 10_000 * child["vsize"],
           f"a child of {child_fee} sat for a parent of {entry['vsize']} vB shows nothing of maxfeerate")
    health(vault.ports, True)
    packaged = [(txid, core("getrawtransaction", txid)) for txid in (escape_txid, event["child"])]
    # Peers keep minrelaytxfee for a non-TRUC parent, so the package is mined where it was submitted.
    core.mine(relay=False)
    insist(core.confirmed(escape_txid) and core.confirmed(event["child"]), "package not confirmed")
    witness_quorum(core, escape_txid, vault)
    log(f"cpfp: parent {escape_txid[:16]} of {entry['vsize']} vB exported past T + horizon to escape-wallet serve, "
        f"package with child {event['child'][:16]} at {child_fee // child['vsize']} sat/vB mined")
    return packaged


def post(link, path, body):
    """One request on an open connection to `escape-wallet serve`, and its status and JSON reply."""
    data = json.dumps(body, separators=(",", ":")).encode()
    link.sendall(f"POST {path} HTTP/1.1\r\nHost: {HOST}\r\nContent-Type: application/json\r\n"
                 f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
    reply = b""
    while b"\r\n\r\n" not in reply:
        chunk = link.recv(4096)
        insist(chunk, "the escape wallet closed the connection before its reply")
        reply += chunk
    head, body = reply.split(b"\r\n\r\n", 1)
    lines = head.decode().split("\r\n")
    length = int(next(line.split(":", 1)[1] for line in lines[1:] if line.lower().startswith("content-length:")))
    while len(body) < length:
        chunk = link.recv(4096)
        insist(chunk, "the escape wallet closed the connection inside its reply")
        body += chunk
    return int(lines[0].split()[1]), json.loads(body)


def crafted_export(vault, wallet, listener, txid, text, vsize, outputs):
    """An export from a client that holds the credential and proves this session, carrying a
    parent of its own making. What the wallet records for it is returned."""
    session = {"wallet_id": vault.v.manifest["wallet_id"], "recipient": 1, "txid": txid,
               "challenge": os.urandom(32).hex()}
    with socket.create_connection((HOST, wallet.port), timeout=30) as link:
        status, reply = post(link, "/session", session)
        answer = reply.get("answer", "")
        insist(status == 200 and hmac.compare_digest(
            reply.get("proof", ""), escape_operator.mac(wallet.credential, "listener", session, answer)),
            f"the escape wallet did not prove the session: {status}")
        status, _ = post(link, "/export", session | {
            "answer": answer, "proof": escape_operator.mac(wallet.credential, "node", session, answer),
            "hex": text, "vsize": vsize, "fee": 0, "outputs": outputs})
    end = time.time() + 30
    while True:
        # A guardian's release pass may still open a session of its own.
        event = json.loads(listener.line(max(1, end - time.time())))
        if event.get("event") != "session":
            return status, event


def crafted_refusals(vault, core, wallet, listener, packaged):
    """`escape-wallet serve` refuses an authenticated export whose parent is not lowercase hex
    or whose stated vsize is not the one Bitcoin Core decodes, also for a parent it has packaged."""
    (parent, parent_hex), (fresh, fresh_hex) = packaged
    decoded = core("decoderawtransaction", fresh_hex)
    outputs = [[0, int(decoded["vout"][0]["value"] * COIN)]]
    cases = (("an unpackaged parent in upper case", fresh, fresh_hex.upper(), decoded["vsize"], outputs,
              "the parent is not lowercase hex"),
             ("an unpackaged parent with a JSON quote", fresh, fresh_hex + '"', decoded["vsize"], outputs,
              "the parent is not lowercase hex"),
             ("an unpackaged parent with a stated vsize one above Core's", fresh, fresh_hex, decoded["vsize"] + 1,
              outputs, "the stated vsize is not the parent's"),
             ("the packaged parent again, in upper case", parent, parent_hex.upper(),
              core("decoderawtransaction", parent_hex)["vsize"], [[0, 1]], "the parent is not lowercase hex"))
    failed = []
    for name, txid, text, vsize, rows, reason in cases:
        status, event = crafted_export(vault, wallet, listener, txid, text, vsize, rows)
        if status != 503 or event != {"event": "refused", "reason": f"export not packaged: {reason}"}:
            failed.append(f"{name}: HTTP {status}, recorded {event}")
    insist(not failed, "escape-wallet serve took a malformed export: " + "; ".join(failed))
    log(f"escape wallet: {len(cases)} authenticated exports with a malformed parent refused")


def unpaired(vault, coin, other):
    """What a coordinator could send of the user's signed files, straight to one guardian: a Hot without its own
    Escape, and an output that no device shows. Each is refused, and nothing is held for the coins."""
    port, sat = vault.ports[1], 10_000
    good, away = (pair(vault.v, point, 20_000_000, sat)[0] for point in (coin, other))
    top, inputs, outputs = psbt_maps(good["escape"])
    blank = psbt_text(top, [{key: value for key, value in row.items() if key[:1] != b"\2"} for row in inputs], outputs)
    beside = l.txout(sat, b"\0\x20" + c.sha256(b"another branch"))
    hot, escape = (l.txout(20_000_000, wpkh(vault.v.destinations[1])), l.txout(coin[2] - 2 * sat, wpkh(vault.v.destinations[0])))
    change, hint = l.txout(coin[2] - 20_000_000 - 2 * sat, vault_script(vault.v)), {c.public(vault.v.user): bytes(12)}
    cases = [("an unsigned Escape", "USER_SIG_INVALID", "spend", good["primary"], blank),
             ("an Escape over another coin", "PSBT_INCONSISTENT", "spend", good["primary"], away["escape"]),
             ("itself as its Escape", "PSBT_INCONSISTENT", "spend", good["primary"], good["primary"])]
    for code, mark in (("CHANGE_NOT_DERIVABLE", True), ("DEST_NOT_ALLOWED", False)):
        for name, outs, at in (("Hot", [hot, change, beside], 2), ("Escape", [escape, beside], 1), ("Refresh", [beside], 0)):
            text = psbt(vault.v, [coin], outs)[0]
            text = with_hints(text, hint, at) if mark else text
            files = {"Hot": (text, good["escape"]), "Escape": (good["primary"], text), "Refresh": (text,)}[name]
            cases.append((f"a hidden output of its {name}", code, "spend" if len(files) == 2 else "refresh", *files))
    for what, code, kind, primary, *rest in cases:
        reply = sign(port, vault.request(kind, primary=primary, **({"escape": rest[0]} if rest else {})))
        insist(reply.get("refusal", {}).get("code") == code, f"a guardian took a request with {what}: {reply}")
    body = json.loads(vault.request("spend", **good))
    del body["spend"]["escape"]
    status, _ = l.request(port, "POST", "/sign", json.dumps(body), {"Content-Type": "text/plain"})
    insist(status == 400, f"a guardian took a Hot without an Escape: HTTP {status}")
    insist(l.read_surface(port, "/pending") == {"pending": []}, "a refused pair is pending")
    log(f"pairs: a guardian refused {len(cases) + 1} requests that a device could have signed")


def staged_freeze(vault, core, coin):
    """A Hot-budget refusal under the Duress PIN still stages, arms, and freezes a due Hot."""
    ports, hold = vault.ports, vault.timing["hold_secs"]
    spend, hot_txid, escape_txid = pair(vault.v, coin, 20_000_000, 4000)
    row = accepted(ports[0], vault.request("spend", **spend), hold)
    # Its own Escape: an Escape equal to the resident one would select that slot (DUR-10) and fire at T.
    over, over_hot, over_escape = pair(vault.v, coin, 60_000_000, 5000)
    refused(ports[2], vault.request("spend", "duress", **over), "HOT_BUDGET_EXCEEDED", "hot_budget")
    until(lambda: all(h["locked_down"] for h in (l.read_surface(p, "/healthz") for p in ports)),
          hold + 5, "Lockdown from the staged refusal")
    insist(time.time() < row["first_seen"] + row["remaining_secs"], "Lockdown came after the Hot fire time")
    named = {hot_txid: "frozen Hot", escape_txid: "inert Escape", over_hot: "refused Hot",
             over_escape: "refused Escape"}
    end = row["first_seen"] + row["remaining_secs"] + vault.timing["combine_slack_secs"] + 1
    while True:
        pool = core.pool()
        insist(not pool and core("gettxout", coin[0], coin[1]),
               f"left the federation: {sorted(named.get(txid, 'other') for txid in pool)}")
        if time.time() >= end:
            break
        time.sleep(0.5)
    insist(all(l.read_surface(p, "/pending") == {"pending": [row["commitment_id"]]} for p in ports),
           "frozen Hot left /pending")
    log("freeze: refused Duress staged and armed; the due Hot and both refused members stayed home")


def terminal(vault, binary, cwd, children):
    path = vault.v.sealed / "node-4.toml"
    insist(os.getxattr(path, l.LATCH) == b"1", "Lockdown latch not persisted")
    children[4].kill()
    refused_restart(vault, binary, cwd, 4)
    log("terminal: persisted Lockdown latch; a new guardian's start on the same inode refused with status 123")


def refused_restart(vault, binary, cwd, index):
    """A guardian that stopped is gone with its key: a new one's start on its file is refused."""
    with vault.guardian(f"restart-{index}", index) as again:
        restart = again.call("--start", vault.v.sealed / f"node-{index}.toml", expect=None)
    insist((restart.returncode, restart.stderr) == (123, b"configuration generation has already run\n"),
           "restart on the claimed inode was not refused")


def journey(bindir):
    inventory = []
    binary, verifier = bindir / "btc-policy-node", bindir / "btc-policy-verify"
    with c.ram_folder("policy-journey-") as root, l.stopping_guardians(), ExitStack() as stack:
        cwd = root / "cwd"
        cwd.mkdir()
        core = stack.enter_context(Core(root, inventory).running())

        a = Vault("a", root, [core.backend] * 5, inventory, binary=binary)
        ceremony_checks(a, binary, verifier, cwd)
        deposit_address(a, core, bindir / "btc-policy-operator")
        deposit, spare = core.fund(a.v, COIN), core.fund(a.v, 50_000_000)
        core.mine()
        with a.nodes(binary, cwd):
            health(a.ports, False)
            # WTC-6: each node builds its own watch-only descriptor wallet and serves from it.
            wallet_serving(a.ports, [True] * 5)
            cold = scans(core)
            change, latest_fire, normal = hot_spend(a, core, deposit, spare)
            consolidated = refresh(a, core, [change, spare])
            lockdown_escape(a, core, consolidated, *duress_escape(a, core, consolidated, latest_fire, normal), held=True)
            health(a.ports, True, wallet=True)
            insist(scans(core) == cold, "a node ran a full UTXO-set scan while its descriptor wallet served")
            log("vault cache: five descriptor wallets served the Hot spend, the Refresh and the Escape "
                "with no full UTXO-set scan")

        wallet = EscapeWallet(inventory, root, core)
        b = Patient("b", root, [core.backend] * 5, inventory, wallet, binary=binary)
        d = Patient("d", root, [core.backend] * 5, inventory, binary=binary)
        coins, coin = core.fund_many(b.v, [COIN] + [1_000_000] * 81), core.fund(d.v, COIN)
        core.mine()
        with wallet.serving(bindir / "btc-policy-operator", b, core) as listener, b.nodes(binary, cwd), \
                d.nodes(binary, cwd):
            # DUR-37: no node of d has an operator, and the signed fee is below the requirement. Bitcoin
            # Core counts the delta, so it takes the Escape, and its verdict decides.
            _, _, raised = below_floor(d, coin)
            core("prioritisetransaction", raised, 0, 10_000)
            packaged = cpfp_package(b, core, listener, coins)
            until(lambda: core.known(raised), d.timing["combine_slack_secs"],
                  "the Escape that only a delta lifts above the floor")
            log(f"verdict: Escape {raised[:16]} below the requirement left on Bitcoin Core's acceptance")
            crafted_refusals(b, core, wallet, listener, packaged)

        cv = Vault("c", root, [core.backend] * 5, inventory, binary=binary)
        coin, spare = core.fund(cv.v, COIN), core.fund(cv.v, COIN)
        core.mine()
        with cv.nodes(binary, cwd) as children:
            unpaired(cv, coin, spare)
            staged_freeze(cv, core, coin)
            terminal(cv, binary, cwd, children)
    log("journey: PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bindir", type=Path, help="directory holding the built binaries")
    args = parser.parse_args()
    insist(os.getpid() == 1, "the journey requires its own PID namespace")
    l.loopback_up()
    try:
        journey(install_binaries(args.bindir))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"journey: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
