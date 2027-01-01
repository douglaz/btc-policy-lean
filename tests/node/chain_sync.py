"""A scan that outlives every deadline, on a real Bitcoin Core behind a proxy.

Five guardians start beside proxies that drop the reply of the first scan and hold that of the
second. While it is held the vault gets its only coin, blocks arrive and a Duress Escape falls due: no
guardian fires it, and none scans for it. The reply then arrives, the caches walk to the tip and
the same Escape leaves inside its window, and once more after Core evicts it. The guardians run in the test binary with the backend's
times scaled down 30 times. The operator is the installed one, with its production times. One guardian's
Core has no wallets, so only the walk keeps its cache, and a block that the chain replaces costs it no scan.

A second vault then has a Core with a large mempool and steady arrivals. Its guardians run with their
production times, and the Escape still leaves soon after its deadline."""

import argparse
from contextlib import ExitStack, contextmanager
import hashlib
import http.client
import http.server
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import journey as j
import lifecycle as l
from ceremony import insist

# quick, poll, stall, retry, retryMax and refresh of Node.Rpc.Limits, in milliseconds.
LIMITS = (2000, 330, 20000, 33, 2000, 330)
SCAN = "scantxoutset start"
# The busy mempool: its transactions before the spend, how many a second arrive, and the longest
# time in seconds from T to the Escape.
RESIDENTS, ARRIVALS, LATEST = 20_000, 20, 15


class Relay(http.server.BaseHTTPRequestHandler):
    """Hands each request to Core. The reply waits for what the proxy's rule returns: an event
    holds it, `False` drops the connection, and bytes follow the complete reply."""
    protocol_version = "HTTP/1.1"

    def log_message(self, *_):
        pass

    def do_POST(self):
        self.close_connection = True
        body = self.rfile.read(int(self.headers["Content-Length"]))
        calls = [f"{call['method']} {call['params'][0]}" if call["method"] == "scantxoutset" else call["method"]
                 for call in json.loads(body)]
        if self.server.walletless and (self.path != "/" or calls[0] == "createwallet"):
            return self.answer(200, json.dumps([
                {"jsonrpc": "2.0", "id": call["id"], "error": {"code": -32601, "message": "Method not found"}}
                for call in json.loads(body)]).encode())
        client = http.client.HTTPConnection(j.HOST, self.server.core.rpc)
        try:
            client.request("POST", self.path, body, {"Authorization": self.headers["Authorization"]})
            reply = client.getresponse()
            status, data = reply.status, reply.read()
        finally:
            client.close()
        with self.server.lock:
            nth = self.server.calls.count(calls[0])
            self.server.calls += calls
        gate = self.server.rule(calls[0], nth)
        if gate is False:
            return
        tail = gate if isinstance(gate, bytes) else b""
        if gate is not None and not tail:
            gate.wait(120)
        self.answer(status, data, tail)

    def answer(self, status, data, tail=b""):
        try:
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data + tail)
        except (BrokenPipeError, ConnectionResetError):
            pass


class Proxy(http.server.ThreadingHTTPServer):
    daemon_threads = True

    def __init__(self, core, rule, walletless=False):
        super().__init__((j.HOST, 0), Relay)
        self.core, self.rule, self.calls, self.lock = core, rule, [], threading.Lock()
        self.walletless = walletless
        self.backend = {"rpc_addr": f"{j.HOST}:{self.server_port}", "auth": core.auth}
        threading.Thread(target=self.serve_forever, daemon=True).start()

    def __exit__(self, *_):
        self.shutdown()
        self.server_close()


class Vault(j.Vault):
    held = tuple(range(5))
    limits = LIMITS

    def backed(self, proxies):
        """The proxies in node order: the ceremony numbers nodes by signing key."""
        return [proxies[index] for index in self.spawned]


def sync(ports):
    rows = [l.read_surface(port, "/healthz") for port in ports]
    for row in rows:
        l.check_health(row, row["locked_down"])
    return [row["vault_chain_sync"] for row in rows]


def guardians(root, core, inventory, binary, operator, cwd):
    release = threading.Event()

    def rule(call, nth):
        if call == SCAN:
            return False if nth == 0 else release
        # The wallet's first history range loses its reply too.
        return False if call == "rescanblockchain" and nth == 0 else None

    with ExitStack() as stack:
        proxies = [stack.enter_context(Proxy(core, rule, walletless=index == 4)) for index in range(5)]
        vault = Vault("a", root, [proxy.backend for proxy in proxies], inventory, binary=binary)
        with vault.nodes(binary, cwd):
            begun = time.time()
            j.until(lambda: all(proxy.calls.count(SCAN) == 2 for proxy in proxies), 10, "every second scan")
            # The scans have run in Core, so only the walk can find this coin.
            coin = core.fund(vault.v, j.COIN)
            core.mine(3)
            spend, hot_txid, escape_txid = j.pair(vault.v, coin, 10_000_000, 4000)
            row = j.accepted(vault.ports[3], vault.request("spend", "duress", **spend), vault.timing["hold_secs"])
            deadline = row["first_seen"] + vault.timing["duress_delay_secs"]
            core.mine(3)
            # Its second reads outlast T, so it runs beside the wait for Lockdown.
            status = subprocess.Popen([operator, "status", "--sealed", vault.v.sealed], env={}, cwd=cwd,
                                      stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            stack.callback(status.wait)
            stack.callback(status.kill)
            j.wait_lockdown(vault.ports, deadline)
            while time.time() < max(deadline + 5, begun + 4 * LIMITS[0] / 1000):
                insist(not core.pool(), "a guardian fired without a cache")
                insist(all(row["state"] == "scanning" and not row["automatic_escape_chain_ready"]
                           for row in sync(vault.ports)), f"chain sync during the scan: {sync(vault.ports)}")
                time.sleep(0.5)
            j.log(f"scan replies held for {time.time() - begun:.0f} s, past the scaled deadline of "
                  f"{LIMITS[0] / 1000:.0f} s; the due Escape waited")
            shown = status.communicate(timeout=30)[0].decode()
            insist(status.returncode == 3 and shown.count("AUTOMATIC ESCAPE UNAVAILABLE") == 5,
                   f"status hides a running scan: {shown}")
            release.set()
            j.until(lambda: escape_txid in core.pool(), vault.timing["combine_slack_secs"] - 6, "the Escape after the scan")
            insist(hot_txid not in core.pool(), "the Duress Hot entered a mempool")
            # Core drops the Escape as too old. Every wallet still knows it and hides the coin it spends.
            j.until(lambda: all(proxy.calls.count("listsinceblock") for proxy in proxies[:4]), 15, "every wallet's first read")
            sent = lambda: sum(proxy.calls.count("sendrawtransaction") for proxy in proxies)
            before = sent()
            core("setmocktime", int(time.time()) + 15 * 86400)
            core("sendtoaddress", core.address, 1, wallet="miner")
            j.until(lambda: sent() > before and escape_txid in core.pool(), 10, "the evicted Escape again")
            core("setmocktime", 0)
            core.mine()
            j.witness_quorum(core, escape_txid, vault)
            j.until(lambda: all(row["state"] == "ready" for row in sync(vault.ports)), 15, "every cache at the tip")
            serving = [not proxy.walletless for proxy in vault.backed(proxies)]
            j.wallet_serving(vault.ports, serving, 30)
            insist(all(proxy.calls.count(SCAN) == 2 for proxy in proxies), "the arriving blocks cost another scan")
            insist(all(proxy.calls.count("rescanblockchain") >= 2 for proxy in proxies[:4]),
                   "the history range whose reply was lost was not asked again")
            j.log(f"Escape {escape_txid[:16]} left after the scan and was mined; every cache is ready and every wallet serves")
            # The block that confirmed the Escape is replaced by another that confirms it again. The report
            # lags the chain by a refresh, so each cache first gets the time to take the old block.
            time.sleep(6 * LIMITS[5] / 1000)
            core("invalidateblock", core("getbestblockhash"))
            core("generatetoaddress", 1, core("getnewaddress", wallet="miner"))
            insist(core.confirmed(escape_txid), "the replacement block left the Escape out")
            time.sleep(6 * LIMITS[5] / 1000)
            j.until(lambda: all(row["state"] == "ready" for row in sync(vault.ports)), 15, "every cache after the replaced block")
            insist(all(proxy.calls.count(SCAN) == 2 for proxy in proxies), "a replaced block cost a scan")
            j.wallet_serving(vault.ports, serving, 30)
            j.log("a replaced block cost no scan, with and without a wallet")
        return vault


@contextmanager
def planning(operator, vault, proxy, auth, cwd, out, to=None):
    child = subprocess.Popen([str(part) for part in (
        operator, "recover", "plan", "--sealed", vault.v.sealed, "--core", proxy.backend["rpc_addr"], "--core-auth", auth,
        "--to", to or proxy.core.address, "--fee", 1000, "--out", out)], env={}, cwd=cwd, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE)
    try:
        yield child
    finally:
        if child.poll() is None:
            child.kill()
            child.wait()


def plans(vault, core, operator, auth, cwd):
    """One plan over a held scan, arriving blocks and a dropped block read. Then an interrupt in the
    scan, in the walk and in a bracket."""
    core.fund(vault.v, 3 * j.COIN)
    core.mine()
    with Proxy(core, lambda *_: None) as proxy, planning(operator, vault, proxy, auth, cwd, cwd / "typo", "nowhere") as child:
        insist(child.wait(30) == 1 and not proxy.calls, f"a mistyped address cost a call: {proxy.calls}")
    for call in ("getblockchaininfo", SCAN):
        with (Proxy(core, lambda name, _: b" " if name == call else None) as proxy,
              planning(operator, vault, proxy, auth, cwd, cwd / "tail") as child):
            said = child.communicate(timeout=60)[1]
            insist(b"no usable HTTP reply" not in said and proxy.calls.count(SCAN) == 1 and "getrawtransaction" in proxy.calls,
                   f"bytes after the {call} reply changed the plan: {said}")
    release = threading.Event()
    rule = lambda call, nth: release if call == SCAN else False if call == "getblock" and nth == 0 else None
    with Proxy(core, rule) as proxy, planning(operator, vault, proxy, auth, cwd, cwd / "plan") as child:
        j.until(lambda: SCAN in proxy.calls, 10, "the operator's scan")
        core.fund(vault.v, 2 * j.COIN)
        core.mine(2)
        release.set()
        out, said = (text.decode() for text in child.communicate(timeout=60))
        insist(child.returncode == 1 and "2 of 2 coin(s) cannot move yet" in said and out.count("\ncoin ") == 2 and
               proxy.calls.count(SCAN) == 1 and "walked the new blocks to height" in said and
               "Bitcoin Core getblock: Bitcoin Core did not answer" in said, f"operator plan: {child.returncode} {said}")
    with Proxy(core, lambda *_: None) as proxy, planning(operator, vault, proxy, auth, cwd, cwd / "again") as child:
        insist(child.communicate(timeout=60)[0].decode() == out, "the walked plan differs from the plan of a fresh scan")
    for call, lost in ((SCAN, True), ("getblock", False), ("getrawtransaction", False)):
        never = threading.Event()

        def hold(name, nth):
            # The walk needs a block that is newer than the scan.
            if name == SCAN and call == "getblock":
                core.mine()
            return never if name == call else None

        with Proxy(core, hold) as proxy, planning(operator, vault, proxy, auth, cwd, cwd / "never") as child:
            j.until(lambda: call in proxy.calls, 20, f"the operator's {call}")
            child.send_signal(signal.SIGINT)
            out, said = (text.decode() for text in child.communicate(timeout=10))
            never.set()
            insist(child.returncode == 1 and not out and not (cwd / "never").exists() and
                   "interrupted: nothing was composed, sent or deleted" in said and
                   ("may still be finishing the scan" in said) is lost and
                   not any("abort" in name for name in proxy.calls), f"interrupted {call}: {child.returncode} {said}")
    j.log("operator: one scan and a walk gave the plan of a fresh scan; interrupts in the scan, the walk and a "
          "bracket ended with status 1")


class BusyCore(j.Core):
    """A Core that takes many transactions in a short time: it does not check its whole mempool after each."""

    def command(self):
        return [*super().command(), "-checkmempool=0"]

    def send(self, transactions):
        client = http.client.HTTPConnection(j.HOST, self.rpc, timeout=60)
        try:
            client.request("POST", "/", json.dumps([{"jsonrpc": "2.0", "id": n, "method": "sendrawtransaction", "params": [raw]}
                                                    for n, raw in enumerate(transactions)]),
                           {"Authorization": "Basic " + self.auth})
            rows = json.loads(client.getresponse().read())
        finally:
            client.close()
        failed = [row["error"] for row in rows if row.get("error")]
        insist(not failed, f"busy mempool: {failed[:1]}")

    def crowd(self, count, extra):
        """Fills the mempool with `count` transactions that no vault knows. Returns `extra` more, unsent."""
        script = b"\x00\x20" + hashlib.sha256(b"\x51").digest()

        def spend(parent, index, outputs):
            number = b"\xfd" + l.le(len(outputs), 2) if len(outputs) > 252 else l.le(len(outputs), 1)
            body = (b"\x01" + parent + l.le(index, 4) + b"\x00\xfd\xff\xff\xff" + number +
                    b"".join(l.txout(value, script) for value in outputs))
            return ((l.le(2, 4) + b"\x00\x01" + body + b"\x01\x01\x51" + l.le(0, 4)).hex(),
                    l.hash256(l.le(2, 4) + body + l.le(0, 4)))

        # Each fan pays for 2000 transactions. A block has room for eight of them.
        fans = -(-(count + extra) // 2000)
        txid = self("sendtoaddress", self("decodescript", script.hex())["address"],
                    (fans * 6_300_000 + 1_000_000) / j.COIN, wallet="miner")
        index = next(out["n"] for out in self("getrawtransaction", txid, True)["vout"]
                     if out["scriptPubKey"]["hex"] == script.hex())
        raw, root = spend(bytes.fromhex(txid)[::-1], index, [6_300_000] * fans)
        self.send([raw])
        self.mine()
        leaves = []
        for fan in range(fans):
            raw, parent = spend(root, fan, [3_000] * 2000)
            self.send([raw])
            leaves += [spend(parent, n, [2_700])[0] for n in range(2000)]
            if fan % 8 == 7 or fan == fans - 1:
                self.mine()
        for start in range(0, count, 500):
            self.send(leaves[start:start + 500])
        return leaves[count:count + extra]


def busy(root, inventory, binary, cwd):
    """The Escape leaves soon after T beside a large mempool that never stands still, and no guardian
    reads that mempool whole."""
    with BusyCore(root, inventory, "busy-core").running() as core:
        vault = j.Vault("busy", root, [core.backend] * 5, inventory, binary=binary)
        coin = core.fund(vault.v, j.COIN)
        core.mine()
        waiting = core.crowd(RESIDENTS, 90 * ARRIVALS)
        size = core("getmempoolinfo")["size"]
        insist(size >= RESIDENTS, f"the busy mempool holds {size}")
        reads = lambda: (core.path / "regtest" / "debug.log").read_text(errors="replace").count("method=getrawmempool ")
        before = reads()
        done, sent = threading.Event(), []

        def arrive():
            start = time.monotonic()
            for n, raw in enumerate(waiting):
                if done.wait(max(0, start + n / ARRIVALS - time.monotonic())):
                    return
                core.send([raw])
                sent.append(time.monotonic())

        def entered(txid):
            try:
                return core.entered(txid)
            except j.RpcFailure as error:
                insist(error.code == -5, str(error))

        with vault.nodes(binary, cwd):
            # A cache takes its wallet up in the pass after the wallet is ready, and these guardians make one
            # every ten seconds. Beside this mempool a busy machine needs a minute for the five wallets.
            j.until(lambda: all(j.settled(row) for row in j.health(vault.ports, False)), 180, "every cache at the tip")
            arrivals = threading.Thread(target=arrive, daemon=True)
            arrivals.start()
            try:
                spend, _, escape_txid = j.pair(vault.v, coin, 10_000_000, 4000)
                row = j.accepted(vault.ports[0], vault.request("spend", "duress", **spend), vault.timing["hold_secs"])
                deadline = row["first_seen"] + vault.timing["duress_delay_secs"]
                j.wait_lockdown(vault.ports, deadline)
                j.until(lambda: entered(escape_txid), max(1, deadline + LATEST - time.time()), "the Escape beside a busy mempool")
                delay = entered(escape_txid) - deadline
            finally:
                done.set()
                arrivals.join()
        rate = (len(sent) - 1) / (sent[-1] - sent[0])
        insist(0 <= delay <= LATEST and rate > ARRIVALS / 2, f"Escape {delay} s after T at {rate:.1f} arrivals a second")
        insist(reads() == before, "a guardian read the whole mempool")
        j.log(f"Escape {escape_txid[:16]} entered a mempool of {size} {delay} s after T, with {rate:.0f} arrivals a second")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bindir", type=Path, help="directory holding the built binaries")
    bindir = parser.parse_args().bindir
    insist(os.getpid() == 1, "the run requires its own PID namespace")
    subprocess.run([shutil.which("ip"), "link", "set", "lo", "up"], check=True)
    inventory = []
    try:
        installed = j.install_binaries(bindir)
        operator = installed / "btc-policy-operator"
        with c.ram_folder("policy-chain-sync-") as root, l.stopping_guardians(), ExitStack() as stack:
            cwd = root / "cwd"
            cwd.mkdir()
            core = stack.enter_context(j.Core(root, inventory).running())
            auth = root / "core.auth"
            c.write_private(auth, f"fixture:{core.password}\n")
            vault = guardians(root, core, inventory, installed / "btc-policy-node", operator, cwd)
            plans(vault, core, operator, auth, cwd)
            busy(root, inventory, installed / "btc-policy-node", cwd)
        j.log("chain sync: PASS")
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"chain sync: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
