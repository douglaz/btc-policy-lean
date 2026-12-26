"""A scan that outlives every deadline, on a real Bitcoin Core behind a proxy.

Five guardians start beside proxies that drop the reply of the first scan and hold that of the
second. While it is held the vault gets its only coin, blocks arrive and a Duress Escape falls due: no
guardian fires it, and none scans for it. The reply then arrives, the caches walk to the tip and
the same Escape leaves inside its window, and once more after Core evicts it. The guardians run in the test binary with the backend's
times scaled down 30 times. The operator is the installed one, with its production times."""

import argparse
from contextlib import ExitStack, contextmanager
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

    def __init__(self, core, rule):
        super().__init__((j.HOST, 0), Relay)
        self.core, self.rule, self.calls, self.lock = core, rule, [], threading.Lock()
        self.backend = {"rpc_addr": f"{j.HOST}:{self.server_port}", "auth": core.auth}
        threading.Thread(target=self.serve_forever, daemon=True).start()

    def __exit__(self, *_):
        self.shutdown()
        self.server_close()


class Vault(j.Vault):
    held = tuple(range(5))
    limits = LIMITS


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
        proxies = [stack.enter_context(Proxy(core, rule)) for _ in range(5)]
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
            shown = subprocess.run([operator, "status", "--sealed", vault.v.sealed], env={}, cwd=cwd,
                                   capture_output=True, timeout=30)
            insist(shown.returncode == 3 and shown.stdout.count(b"AUTOMATIC ESCAPE UNAVAILABLE") == 5,
                   f"status hides a running scan: {shown.stdout.decode()}")
            j.wait_lockdown(vault.ports, deadline)
            while time.time() < max(deadline + 5, begun + 4 * LIMITS[0] / 1000):
                insist(not core.pool(), "a guardian fired without a cache")
                insist(all(row["state"] == "scanning" and not row["automatic_escape_chain_ready"]
                           for row in sync(vault.ports)), f"chain sync during the scan: {sync(vault.ports)}")
                time.sleep(0.5)
            j.log(f"scan replies held for {time.time() - begun:.0f} s, past the scaled deadline of "
                  f"{LIMITS[0] / 1000:.0f} s; the due Escape waited")
            release.set()
            j.until(lambda: escape_txid in core.pool(), vault.timing["combine_slack_secs"] - 6, "the Escape after the scan")
            insist(hot_txid not in core.pool(), "the Duress Hot entered a mempool")
            # Core drops the Escape as too old. Every wallet still knows it and hides the coin it spends.
            j.until(lambda: all(proxy.calls.count("listsinceblock") for proxy in proxies), 15, "every wallet's first read")
            sent = lambda: sum(proxy.calls.count("sendrawtransaction") for proxy in proxies)
            before = sent()
            core("setmocktime", int(time.time()) + 15 * 86400)
            core("sendtoaddress", core.address, 1, wallet="miner")
            j.until(lambda: sent() > before and escape_txid in core.pool(), 10, "the evicted Escape again")
            core("setmocktime", 0)
            core.mine()
            j.witness_quorum(core, escape_txid, vault)
            j.until(lambda: all(row["state"] == "ready" for row in sync(vault.ports)), 15, "every cache at the tip")
            j.wallet_serving(vault.ports, [True] * 5, 30)
            insist(all(proxy.calls.count(SCAN) == 2 for proxy in proxies), "the arriving blocks cost another scan")
            insist(all(proxy.calls.count("rescanblockchain") >= 2 for proxy in proxies),
                   "the history range whose reply was lost was not asked again")
            j.log(f"Escape {escape_txid[:16]} left after the scan and was mined; every cache is ready and every wallet serves")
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
        insist(child.wait(30) == 1 and proxy.calls and SCAN not in proxy.calls, "a mistyped address cost a scan")
    for call in ("getblockchaininfo", SCAN):
        with (Proxy(core, lambda name, _: b" " if name == call else None) as proxy,
              planning(operator, vault, proxy, auth, cwd, cwd / "tail") as child):
            insist(child.wait(30) == 1 and b"framing" in child.stderr.read() and proxy.calls.count(call) == 1,
                   f"bytes after the {call} reply were ignored")
    release = threading.Event()
    rule = lambda call, nth: release if call == SCAN else False if call == "getblock" and nth == 0 else None
    with Proxy(core, rule) as proxy, planning(operator, vault, proxy, auth, cwd, cwd / "plan") as child:
        j.until(lambda: SCAN in proxy.calls, 10, "the operator's scan")
        core.fund(vault.v, 2 * j.COIN)
        core.mine(2)
        release.set()
        out, said = (text.decode() for text in child.communicate(timeout=60))
        insist(child.returncode == 0 and proxy.calls.count(SCAN) == 1 and "walked the new blocks to height" in said and
               "Bitcoin Core getblock: Bitcoin Core did not answer" in said, f"operator plan: {child.returncode} {said}")
    with Proxy(core, lambda *_: None) as proxy, planning(operator, vault, proxy, auth, cwd, cwd / "again") as child:
        insist(child.communicate(timeout=60)[0].decode().replace("/again", "/plan") == out,
               "the walked plan differs from the plan of a fresh scan")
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
        j.log("chain sync: PASS")
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"chain sync: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
