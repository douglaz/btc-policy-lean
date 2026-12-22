"""Revision-5 3-of-5 federation over five Bitcoin Core regtest backends.

Runs as PID 1 of the private PID, mount and network namespaces that
tests/regtest/run.sh creates, over the installed node and verifier only. Every
vault, key, configuration and chain lives on that namespace's tmpfs. Signer i of
every vault uses its own bitcoind i; the five daemons form a loopback peer mesh
and the harness mines on daemon 0. Signer 4 and daemon 4 sit in a nested network
namespace whose only links to the rest are same-port TCP forwarders the harness
can cut. Five fresh vaults:

  A  ceremony checks, Hot spend, Refresh, Duress with a standalone Escape, and
     daemon 4 down across T
  B  below-floor Escape withheld from a listener that lacks the operator's
     credential and exported once it proves it, then an underpaying package and a paying one
  C  refused Duress freeze, then terminal generation
  R  cold 2-of-3 Recovery refused before its CSV lock and mined after it, then
     a Duress armed by five and left with two signers before T
  D  stale envelope, Carrier across a healed partition, minority crash, quorum
     loss holding a due Hot, and the Recovery rescue
"""
import argparse
from contextlib import ExitStack, contextmanager
import fcntl
import json
import os
from pathlib import Path
import shutil
import signal
import socket
import struct
import subprocess
import sys
import threading
import time
import tomllib

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parents[1] / "node")]
import ceremony as c
import journey as j
import lifecycle as l
from ceremony import insist
from journey import COIN, HOST, TIMING, log, until
from s25_ingress import envelope

# The daemon started without its wallet: its signers serve the vault cache from cold scans.
WALLETLESS = 3
# Canonical BIP68 time lock of 4 x 512 s: short enough to mature on regtest.
LOCK = 0x00400000 | 4
NET = os.CLONE_NEWNET
# The run owns its network namespace, so ports below the ephemeral range never collide.
l.port = iter(range(20000, 32000)).__next__


def loopback_up():
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:
        flags = struct.unpack("16sH14x", fcntl.ioctl(probe, 0x8913, struct.pack("16sH14x", b"lo", 0)))[1]
        fcntl.ioctl(probe, 0x8914, struct.pack("16sH14x", b"lo", flags | 1))


def in_thread(work):
    """Run `work` on a fresh thread, so a namespace switch stays on that thread."""
    result = []
    worker = threading.Thread(target=lambda: result.append(_attempt(work)))
    worker.start()
    worker.join()
    value, error = result[0]
    if error is not None:
        raise error
    return value


def _attempt(work):
    try:
        return work(), None
    except Exception as error:
        return None, error


def pipe(source, sink, done):
    try:
        while data := source.recv(65536):
            sink.sendall(data)
        sink.shutdown(socket.SHUT_WR)
        if done.acquire(blocking=False):
            return
    except OSError:
        pass
    source.close()
    sink.close()


class Link(threading.Thread):
    """A loopback TCP forwarder from one namespace to the same port in another."""

    def __init__(self, port, listen_ns, connect_ns):
        super().__init__(daemon=True)
        self.port, self.connect_ns, self.cut, self.live = port, connect_ns, False, []
        self.lock = threading.Lock()
        self.refused = threading.Event()

        def bind():
            os.setns(listen_ns, NET)
            return socket.create_server((HOST, port))

        self.listener = in_thread(bind)
        self.start()

    def run(self):
        os.setns(self.connect_ns, NET)
        while True:
            try:
                inbound, _ = self.listener.accept()
            except OSError:
                return
            with self.lock:
                if self.cut:
                    self.refused.set()
                    inbound.close()
                    continue
            try:
                outbound = socket.create_connection((HOST, self.port), timeout=5)
            except OSError:
                inbound.close()
                continue
            outbound.settimeout(None)
            with self.lock:
                if self.cut:
                    self.refused.set()
                    inbound.close()
                    outbound.close()
                    continue
                self.live = [s for s in self.live if s.fileno() >= 0] + [inbound, outbound]
            done = threading.Semaphore(1)
            for source, sink in ((inbound, outbound), (outbound, inbound)):
                threading.Thread(target=pipe, args=(source, sink, done), daemon=True).start()

    def sever(self):
        with self.lock:
            self.cut = True
            for live in self.live:
                try:
                    live.shutdown(socket.SHUT_RDWR)
                except OSError:
                    pass

    def heal(self):
        with self.lock:
            self.cut = False


class Island:
    """A nested network namespace for signer 4 and its backend."""

    def __init__(self):
        loopback_up()
        self.home = os.open("/proc/thread-self/ns/net", os.O_RDONLY)

        def create():
            os.unshare(NET)
            loopback_up()
            return os.open("/proc/thread-self/ns/net", os.O_RDONLY)

        self.net = in_thread(create)

    def wrap(self, command):
        return [shutil.which("nsenter"), f"--net=/proc/{os.getpid()}/fd/{self.net}", *map(str, command)]

    def link(self, port, inward):
        return Link(port, *((self.home, self.net) if inward else (self.net, self.home)))

    def call(self, work, *args):
        """Run `work` with sockets opened inside the island."""
        def inside():
            os.setns(self.net, NET)
            return work(*args)
        return in_thread(inside)


class Daemon(j.Core):
    def __init__(self, root, inventory, index, island):
        super().__init__(root, inventory, f"core-{index}")
        self.index, self.island, self.p2p = index, island, l.port()

    def mesh(self, lower):
        """Listen on its own P2P port and dial every lower-numbered daemon."""
        self.network = (f"listen=1\ndiscover=0\nbind={HOST}:{self.p2p}\n" +
                        "".join(f"addnode={HOST}:{peer.p2p}\n" for peer in lower) +
                        # WTC-6's fallback: the signers beside daemon 3 have no wallet RPC.
                        ("disablewallet=1\n" if self.index == WALLETLESS else ""))
        if self.index == 4:
            for peer in lower:
                self.island.link(peer.p2p, inward=False)
            self.island.link(self.rpc, inward=True)

    def command(self):
        command = super().command()
        return self.island.wrap(command) if self.index == 4 else command


class Chain:
    """Five backends seen as one: mining on daemon 0, every check on every daemon that is up."""

    fund = j.Core.fund

    def __init__(self, daemons):
        self.daemons = daemons
        self.address = None

    def __call__(self, method, *params, wallet=""):
        return self.daemons[0](method, *params, wallet=wallet)

    def live(self):
        return [daemon for daemon in self.daemons if daemon.up]

    def pool(self):
        return set().union(*(daemon.pool() for daemon in self.live()))

    def entered(self, txid):
        return min(daemon.entered(txid) for daemon in self.live() if txid in daemon.pool())

    def synced(self):
        tip = self("getbestblockhash")
        until(lambda: all(daemon("getbestblockhash") == tip for daemon in self.live()), 60,
              "every backend at the miner's tip")

    def mine(self, count=1, relay=True):
        """Wait until every backend holds every pooled transaction (unless `relay` is off), mine on
        daemon 0, and wait until every backend is at the new tip."""
        pooled = self.pool()
        until(lambda: not relay or all(pooled <= daemon.pool() for daemon in self.live()), 60,
              "relay of every pooled transaction to every backend")
        hashes = self.daemons[0].mine(count)
        self.synced()
        return hashes

    def confirmed(self, txid):
        return all(daemon.confirmed(txid) for daemon in self.live())

    @contextmanager
    def running(self):
        with ExitStack() as cleanup:
            for index, daemon in enumerate(self.daemons):
                daemon.mesh(self.daemons[:index])
            for daemon in self.daemons:
                cleanup.callback(daemon.stop)
                daemon.start()
            self.daemons[0].miner()
            self.address = self.daemons[0].address
            until(lambda: all(len(d("getpeerinfo")) == 4 for d in self.daemons), 60, "the backend peer mesh")
            self.synced()
            log("chain: five regtest daemons in a full peer mesh")
            yield self
            insist(all(d.child is not None and d.child.poll() is None for d in self.daemons),
                   "a bitcoind was missing at the end of the run")


class Vault(j.Vault):
    """The guardian spawned k-th uses backend k; the one spawned last runs in the island, and
    its channel crosses forwarders. The test holds the key of the one spawned second, whose
    envelopes it signs."""

    held = (1,)

    def __init__(self, name, root, chain, inventory, island, operator=None, *, binary):
        self.island = island
        backends = [daemon.backend for daemon in chain.daemons]
        super().__init__(name, root, backends, inventory, operator, binary=binary, recovery_lock=LOCK)
        configured = [tomllib.loads(path.read_text())["chain_backend"] for _, path, _, _ in c.startups(self.v)]
        insist(configured == [backends[spawned] for spawned in self.spawned]
               and len({backend["rpc_addr"] for backend in configured}) == 5,
               "the sealed nodes do not use five distinct assigned backends")
        # The node in the island, beside daemon 4.
        self.islanded = self.node(4)
        self.links = [island.link(port, inward=False) for index, port in enumerate(self.ports)
                      if index != self.islanded]
        # Key ordering can put the sole exporter on the island. Its operator
        # listens in the outer namespace, even when the exporter does not.
        if operator is not None and self.islanded == 0:
            self.links.append(island.link(operator.server_port, inward=False))
        self.links.append(island.link(self.ports[self.islanded], inward=True))

    def wrap(self, spawned):
        return self.island.wrap if spawned == 4 else list


@contextmanager
def serving(operator):
    worker = threading.Thread(target=operator.serve_forever)
    worker.start()
    try:
        yield operator
    finally:
        operator.shutdown()
        worker.join()
        operator.server_close()


def pending(ports, rows):
    return all(l.read_surface(port, "/pending") == {"pending": rows} for port in ports)


def accept_hot(vault, coin, port=0):
    spend, hot_txid, _ = j.pair(vault.v, coin, 10_000_000, 4000)
    row = j.accepted(vault.ports[port], vault.request("spend", **spend), vault.timing["hold_secs"])
    return row, hot_txid, (hot_txid, 1, coin[2] - 10_000_000 - 5000)


def scenario_a(a, chain, binary, cwd, deposit, spare):
    with a.nodes(binary, cwd):
        j.health(a.ports, False)
        # WTC-6: four signers serve the vault cache from their descriptor wallets; the one beside
        # the walletless daemon falls back to cold scans and says so.
        walletless = a.node(WALLETLESS)
        j.wallet_serving(a.ports, [node != walletless for node in range(5)])
        cold = [j.scans(daemon) for daemon in chain.daemons]
        change, latest_fire, normal = j.hot_spend(a, chain, deposit, spare)
        coin = j.refresh(a, chain, [change, spare])
        again, _ = j.psbt(a.v, [coin], [l.txout(coin[2] - 5000, j.vault_script(a.v))])
        j.refused(a.ports[1], a.request("refresh", primary=again), "REFRESH_TOO_SOON", "refresh_min_interval")
        log("refresh: mined on all 5 backends; the consolidated coin starts a new age (REFRESH_TOO_SOON)")
        deadline, hot_txid, escape_txid = j.duress_escape(a, chain, coin, latest_fire, normal, margin=5)
        chain.daemons[4].stop(kill=True)
        node = a.islanded
        insist(l.read_surface(a.ports[node], "/healthz")["locked_down"] is False and time.time() < deadline,
               f"node {node} latched before T, or its backend went down after T")
        log(f"outage: daemon 4 killed while node {node}, its signer, is armed and unlatched before T")
        j.lockdown_escape(a, chain, coin, deadline, hot_txid, escape_txid)
        log(f"outage: node {node} latched at T and refused /sign with FRAUD_SUSPECTED while its backend was down")
        after = [j.scans(daemon) for daemon in chain.daemons]
        insist(all(after[i] == cold[i] for i in range(4) if i != WALLETLESS) and after[WALLETLESS] > cold[WALLETLESS],
               f"cold scans by daemon before and after the Escape: {cold} {after}")
        # Node `node` lost its backend, daemon 4, at the outage: its flag is not read here.
        insist([l.read_surface(port, "/healthz")["vault_wallet_serving"] for index, port in enumerate(a.ports)
                if index != node] == [index != walletless for index in range(5) if index != node],
               "vault_wallet_serving after the Escape")
        log(f"vault cache: the Escape released on descriptor wallets, with no full UTXO-set scan on daemons 0 to 2, "
            f"while node {walletless} beside the walletless daemon {WALLETLESS} served it from cold scans")
        chain.daemons[4].start()
        chain.synced()
        insist(chain.daemons[4].confirmed(escape_txid), "restarted daemon 4 did not confirm the Escape")
        log("outage: daemon 4 restarted and resynced with the mesh")


def scenario_b(b, chain, operator, coin, binary, cwd):
    window = TIMING["duress_delay_secs"] + TIMING["combine_slack_secs"]
    with b.nodes(binary, cwd):
        operator.expected = b"operator:wrong-credential"
        _, deadline, escape_txid = j.below_floor(b, coin)

        def rejected():
            if operator.errors:
                raise ValueError("escape operator failed during the credential refusal") from operator.errors[0]
            insist(not operator.parents and not operator.rejected,
                   "a listener with the wrong credential was sent the parent")
            return len(operator.sessions) >= 2

        until(rejected, window, "two sessions refused on the wrong credential")
        refused = len(operator.sessions)
        operator.expected = operator.credential
        parent = j.exported(b, chain, operator, coin, deadline, escape_txid)
        insist(not operator.rejected, "the node sent an export its own session did not prove")
        log(f"cpfp: the node refused {refused} sessions with a wrong-credential listener and "
            "exported nothing to it, then retried in its window")
        child, child_txid = j.child(chain, b, parent, 50)
        package = chain("submitpackage", [parent["hex"], child])
        results = list(package["tx-results"].values())
        txids = {escape_txid, child_txid}
        insist(package["package_msg"] == "transaction failed" and len(results) == 2 and
               {row["txid"] for row in results} == txids and
               all(row.get("error", "").startswith("min relay fee not met") for row in results),
               "underpaying package did not report a fee refusal for both transactions")
        insist(not txids & chain.pool(), "a refused package member entered a mempool")
        log("cpfp: submitpackage reported a fee refusal for both underpaying package members")
        j.submit_package(b, chain, parent, *j.child(chain, b, parent, 20000))


def recovery_tx(vault, chain, coins, fee=10000):
    """Cold 2-of-3 Recovery: nSequence is the lock, the witness is the recovery branch."""
    script = bytes.fromhex(chain("getaddressinfo", chain.address, wallet="miner")["scriptPubKey"])
    ws = l.witness(vault.v)
    output = l.txout(sum(value for *_, value in coins) - fee, script)
    tx, digests = j.unsigned(vault.v, coins, [output], LOCK)
    stacks = b""
    for digest in digests:
        stack = [b"", *(l.low_s(key, digest) + b"\x01" for key in vault.v.recovery[::2]), b"", ws]
        stacks += bytes([len(stack)]) + b"".join(map(l.blob, stack))
    return (tx[:4] + b"\x00\x01" + tx[4:-4] + stacks + tx[-4:]).hex(), l.hash256(tx)[::-1].hex()


def recover(chain, coins, transaction, ports, via):
    raw, txid = transaction
    insist(chain.daemons[via]("sendrawtransaction", raw) == txid, "backend did not submit the expected Recovery")
    chain.mine()
    insist(chain.confirmed(txid), "Recovery not confirmed")
    expected = sorted((f"{tx}:{index}", "RECOVERY_PATH_SPEND") for tx, index, _ in coins)

    def alerted(port):
        alerts = l.read_surface(port, "/events?since=0")["alerts"]
        return sorted((row["outpoint"], row["kind"]) for row in alerts if row.get("spend_txid") == txid) == expected

    until(lambda: all(alerted(port) for port in ports), 40, "RECOVERY_PATH_SPEND on every watchtower")
    return txid


def cold_recovery(r, chain, coin):
    """The 2-of-3 Recovery is refused before its CSV lock and mined after it."""
    transaction = recovery_tx(r, chain, [coin])
    raw, txid = transaction
    for daemon in chain.daemons:
        verdict = daemon("testmempoolaccept", [raw])[0]
        insist(verdict["txid"] == txid and verdict["allowed"] is False and
               verdict["reject-reason"] == "non-BIP68-final",
               "Recovery accepted before its lock")
    try:
        chain("sendrawtransaction", raw)
        raise ValueError("Recovery broadcast before its lock")
    except j.RpcFailure as error:
        insist("non-BIP68-final" in str(error), "Recovery refused for another reason")
    log("recovery: every backend refuses the 2-of-3 Recovery before its CSV lock (non-BIP68-final)")
    seconds = (LOCK & 0xFFFF) * 512
    stamp = max(chain("getblockchaininfo")["mediantime"], int(time.time())) + seconds + 60
    chain("setmocktime", stamp)
    chain.mine(11)
    chain("setmocktime", 0)
    txid = recover(chain, [coin], transaction, r.ports, 3)
    log(f"recovery: {txid[:16]} mined on 5 backends after the lock; RECOVERY_PATH_SPEND on 5 nodes")


def scenario_r(r, chain, operator, coins, binary, cwd):
    coin, duress = coins
    with r.nodes(binary, cwd) as children:
        cold_recovery(r, chain, coin)
        unavailable_signers(r, chain, operator, children, duress)
        txid = recover(chain, [duress], recovery_tx(r, chain, [duress]), r.ports[:2], 1)
        log(f"signers: cold 2-of-3 Recovery {txid[:16]} rescued the Duress coin; alerts on the survivors")


def stale_envelope(vault):
    """An authenticated envelope held 400 s, past the 300 s freshness window, raises a diagnostic."""
    v = vault.v
    sender, = vault.held_nodes
    recipient = 1 if sender == 0 else 0
    key = int.from_bytes(c.channel_scalar(v.signing_scalars[sender]), "big")
    body = envelope(b"{}", os.urandom(16), int(time.time()) - 400, wallet=bytes.fromhex(v.manifest["wallet_id"]),
                    manifest=bytes.fromhex(v.manifest["manifest_hash"]), key=key, sender=sender, recipient=recipient)
    status, answer = l.request(vault.ports[recipient], "POST", "/channel", body)
    insist(status == 400 and json.loads(answer) == {"status": "REJECTED", "reason": "STALE_TIMESTAMP"},
           f"unexpected stale envelope answer {status} {answer[:80]}")
    alerts = l.read_surface(vault.ports[recipient], "/events?since=0")["alerts"]
    insist([(a["kind"], a["peer_node_id"], a["reject_count"], a["skew_secs"] <= -400) for a in alerts] ==
           [("CHANNEL_FRESHNESS_REJECT", sender, 1, True)], "freshness diagnostic on /events")
    log(f"partition: a 400 s old envelope got HTTP {status} STALE_TIMESTAMP and a CHANNEL_FRESHNESS_REJECT alert")


def partitioned_hot(vault, chain, coin):
    """The Carrier to the island's node fails while its links are cut, and a retry delivers it once
    they heal."""
    for link in vault.links:
        link.sever()
    node = vault.islanded
    connected = [port for index, port in enumerate(vault.ports) if index != node]
    row, hot_txid, change = accept_hot(vault, coin, port=1 if node == 0 else 0)
    commit = row["commitment_id"]
    until(lambda: pending(connected, [commit]), 10, "the Hot on the connected nodes")
    def missed():
        insist(vault.island.call(l.read_surface, vault.ports[node], "/pending") == {"pending": []},
               "the Carrier crossed the partition")
        return vault.links[-1].refused.is_set()

    until(missed, 5, "a failed connection to the partitioned signer")
    for link in vault.links:
        link.heal()
    until(lambda: pending(vault.ports, [commit]), 10, "the Carrier retry across the healed partition")
    insist(time.time() < row["first_seen"] + TIMING["hold_secs"], "partition outlasted the Hold")
    log(f"partition: node {node} missed the Carrier while cut off and got it by retry once the links healed")
    j.hot_release(vault, chain, row, hot_txid, vault.ports)
    return change


def kill_signer(child):
    insist(child.process.poll() is None, "signer was already down before SIGKILL")
    child.kill()
    insist(child.process.returncode == -signal.SIGKILL, "signer did not exit from SIGKILL")


def minority_crash(vault, chain, children, coin, binary, cwd):
    for index in (3, 4):
        kill_signer(children[index])
    row, hot_txid, change = accept_hot(vault, coin)
    until(lambda: pending(vault.ports[:3], [row["commitment_id"]]), 10, "the Hot on the three survivors")
    j.hot_release(vault, chain, row, hot_txid, vault.ports[:3])
    for index in (3, 4):
        j.refused_restart(vault, binary, cwd, index)
    log("crash: nodes 3 and 4 SIGKILLed; the other three spent through the Hold; restarts refused with 123")
    return change


def quiet(chain, operator, until_time, named):
    """Nothing leaves the federation, by any backend or the escape operator, until `until_time`."""
    insist(time.time() < until_time, "missed the no-egress observation window")
    while True:
        pool = chain.pool()
        exports = len(operator.sessions) if operator else 0
        insist(not pool and not exports,
               f"left the federation: {sorted(named.get(txid, txid) for txid in pool)}, {exports} operator sessions")
        if time.time() >= until_time:
            break
        time.sleep(1)


def unavailable_signers(vault, chain, operator, children, coin):
    """Armed by all five, then down to two before T: the survivors latch, but cannot assemble the Escape."""
    row, deadline, escape_txid = j.below_floor(vault, coin)
    until(lambda: pending(vault.ports, [row["commitment_id"]]), 8,
          "the Duress commitment on every /pending")
    time.sleep(2)
    for index in (2, 3, 4):
        kill_signer(children[index])
    insist(time.time() < deadline - 3, "signers went down too close to T")
    j.wait_lockdown(vault.ports[:2], deadline)
    quiet(chain, operator, deadline + TIMING["combine_slack_secs"] + 3, {escape_txid: "Escape"})
    insist(chain("gettxout", coin[0], coin[1]), "vault coin spent without a quorum")
    log("signers: nodes 2-4 killed before T; nodes 0 and 1 latched at T and neither sent nor exported the Escape")


def quorum_loss(vault, chain, children, coin):
    """A Hot accepted by three nodes, then node 2 dies: two survivors never reach t shares."""
    row, hot_txid, _ = accept_hot(vault, coin)
    until(lambda: pending(vault.ports[:3], [row["commitment_id"]]), 10, "the Hot on the three live nodes")
    kill_signer(children[2])
    insist(time.time() < row["first_seen"] + TIMING["hold_secs"] - 5, "node 2 died too close to the fire time")
    quiet(chain, None, row["first_seen"] + row["remaining_secs"] + 8, {hot_txid: "held Hot"})
    insist(pending(vault.ports[:2], [row["commitment_id"]]) and chain("gettxout", coin[0], coin[1]),
           "held Hot left the survivors")
    log("quorum: node 2 killed in the Hold; nodes 0 and 1 kept the due Hot without a broadcast")


def scenario_d(d, chain, coins, binary, cwd):
    first, held = coins
    with d.nodes(binary, cwd) as children:
        j.health(d.ports, False)
        stale_envelope(d)
        change = partitioned_hot(d, chain, first)
        minority_crash(d, chain, children, change, binary, cwd)
        quorum_loss(d, chain, children, held)
        txid = recover(chain, [held], recovery_tx(d, chain, [held]), d.ports[:2], 1)
        log(f"quorum: cold 2-of-3 Recovery {txid[:16]} rescued the held coin; RECOVERY_PATH_SPEND on the survivors")


def federation(bindir):
    inventory = []
    binary, verifier = bindir / "btc-policy-node", bindir / "btc-policy-verify"
    with c.ram_folder("policy-federation-") as root, l.stopping_guardians(), ExitStack() as stack:
        cwd = root / "cwd"
        cwd.mkdir()
        island = Island()
        chain = Chain([Daemon(root, inventory, index, island) for index in range(5)])
        operators = [j.Operator(inventory) for _ in range(2)]
        vaults = {name: Vault(name, root, chain, inventory, island, operator, binary=binary)
                  for name, operator in zip("abcrd", [None, operators[0], None, operators[1], None])}
        for operator in operators:
            stack.enter_context(serving(operator))
        stack.enter_context(chain.running())
        j.ceremony_checks(vaults["a"], binary, verifier, cwd)
        for vault in vaults.values():
            result = subprocess.run([verifier, "verify", vault.v.sealed], env={}, cwd=cwd, capture_output=True,
                                    timeout=60)
            insist(result.returncode == 0, "btc-policy-verify refused a sealed set")
        log("ceremony: btc-policy-verify accepted all five sealed vaults")
        a, b, cv, r, d = vaults.values()
        funds = {"a": [COIN, 50_000_000], "b": [COIN], "c": [COIN], "r": [COIN, 50_000_000], "d": [COIN, 50_000_000]}
        coins = {name: [chain.fund(vaults[name].v, amount) for amount in amounts] for name, amounts in funds.items()}
        chain.mine()
        scenario_a(a, chain, binary, cwd, *coins["a"])
        scenario_b(b, chain, operators[0], *coins["b"], binary, cwd)
        with cv.nodes(binary, cwd) as children:
            j.staged_freeze(cv, chain, *coins["c"])
            j.terminal(cv, binary, cwd, children)
        scenario_r(r, chain, operators[1], coins["r"], binary, cwd)
        scenario_d(d, chain, coins["d"], binary, cwd)
    insist(not any(operator.errors for operator in operators), "an escape operator request failed")
    log("federation: PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bindir", type=Path, help="directory holding the built binaries")
    args = parser.parse_args()
    insist(os.getpid() == 1, "the federation requires its own PID namespace")
    try:
        federation(j.install_binaries(args.bindir))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"federation: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
