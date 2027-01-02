"""`spend plan`, `refresh plan`, `recover`, `receive`, `balance` and `rotate` against a real Bitcoin Core.

The test holds every key of its vaults and starts no guardian. Stand-ins take the requests of `rotate sweep`. It signs each planned file with the
program's own signer, adds the nodes' signatures, and lets Core judge and mine the transaction. A proxy
in front of Core changes single replies for the cases that must refuse. No refusal names a transaction."""

import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import fcntl
import http.client
import http.server
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import socket
import subprocess
import sys
import threading
import time
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import hardware as h
import journey as j
import kit as k
import lifecycle as l
import submit as s
from ceremony import insist

METHODS = {"getblockchaininfo", "getbestblockhash", "scantxoutset", "gettxout", "getblockhash", "getblock", "getrawtransaction",
           "getblockheader", "estimatesmartfee", "getmempoolinfo", "gettxspendingprevout"}
RECONCILE = "Send no new request until an independent check of the chain accounts for every coin of the vault"
ONCE = "This wallet's floor counts the change once for the roots its parent spent."
# What the pinned Bitcoin Core's deriveaddresses gives, offline on each network, for the one descriptor of these sets.
FROZEN = {"good-bitcoin": "bc1qfg9u3ac3d4w5j9t54zmqu2agjkl7h0n0cpqh6rkxtc26am6gnaescjhpap",
          "good-signet": "tb1qfg9u3ac3d4w5j9t54zmqu2agjkl7h0n0cpqh6rkxtc26am6gnaes06pw8w",
          "good-regtest": "bcrt1qfg9u3ac3d4w5j9t54zmqu2agjkl7h0n0cpqh6rkxtc26am6gnaeszrtgj5"}
RATE = 2  # The relay floor of journey.Core in sat/vB, above every other floor while there is no estimate.


def size(inputs, *scripts):
    """CHN-34 at 3-of-5."""
    base = 8 + 1 + 41 * inputs + 1 + sum(9 + len(script) for script in scripts)
    return (4 * base + 2 + 621 * inputs + 3) // 4


def mainnet_address(point):
    """BIP-173: the P2WPKH address of a public key on mainnet."""
    letters, bits = "qpzry9x8gf2tvdw0s3jn54khce6mua7l", int.from_bytes(c.hash160(point), "big")
    words = [0, *(bits >> shift & 31 for shift in range(155, -1, -5))]
    check = 1
    for value in (3, 3, 0, 2, 3, *words, *[0] * 6):  # "bc" spread as the BIP says.
        top, check = check >> 25, (check & 0x1FFFFFF) << 5 ^ value
        for index, part in enumerate((0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)):
            check ^= part if top >> index & 1 else 0
    return "bc1" + "".join(letters[word] for word in (*words, *((check ^ 1) >> shift & 31 for shift in range(25, -1, -5))))


def answer(result):
    return b'[{"jsonrpc":"2.0","id":0,"result":' + result + b"}]"


def unestimated(method, *_):
    """The rule of a Bitcoin Core with `-blocksonly`: its fee estimate always fails."""
    if method == "estimatesmartfee":
        return b'[{"jsonrpc":"2.0","id":0,"error":{"code":-32603,"message":"Fee estimation disabled"}}]'


class Relay(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *_):
        pass

    def do_POST(self):
        self.close_connection = True
        body = self.rfile.read(int(self.headers["Content-Length"]))
        (call,) = json.loads(body)
        client = http.client.HTTPConnection(j.HOST, self.server.core.rpc, timeout=60)
        try:
            client.request("POST", self.path, body, {"Authorization": self.headers["Authorization"]})
            data = client.getresponse().read()
        finally:
            client.close()
        earlier = self.server.calls.count((call["method"], call["params"]))
        self.server.calls.append((call["method"], call["params"]))
        data = self.server.rule(call["method"], call["params"], data, earlier) or data
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)


class Proxy(http.server.ThreadingHTTPServer):
    daemon_threads = True

    def __init__(self, core, rule):
        super().__init__((j.HOST, 0), Relay)
        self.core, self.rule, self.calls = core, rule, []
        threading.Thread(target=self.serve_forever, kwargs={"poll_interval": 0.02}, daemon=True).start()

    def __exit__(self, *_):
        self.shutdown()
        self.server_close()

    def count(self, method):
        return sum(name == method for name, _ in self.calls)


class Packet:
    """A planned file: its coins, outputs and input maps."""

    def __init__(self, vault, path):
        self.top, self.maps, self.marks = j.psbt_maps(path.read_text())
        self.vault, self.tx = vault, self.top[b"\0"]
        count, at, points = self.tx[4], 5, []
        for _ in range(count):
            points.append((self.tx[at:at + 32][::-1].hex(), int.from_bytes(self.tx[at + 32:at + 36], "little")))
            at += 41
        self.outputs = []
        for start in range(self.tx[at]):
            at += 1 if start == 0 else 0
            length = self.tx[at + 8]
            self.outputs.append((int.from_bytes(self.tx[at:at + 8], "little"), self.tx[at + 9:at + 9 + length]))
            at += 9 + length
        self.coins = [(*point, int.from_bytes(row[b"\x01"][:8], "little")) for point, row in zip(points, self.maps)]
        self.txid = l.hash256(self.tx)[::-1].hex()
        self.funds = sum(coin[2] for coin in self.coins)
        self.fee = self.funds - sum(amount for amount, _ in self.outputs)

    def final(self):
        """The network form, with the user's signatures from the file and three of the nodes'."""
        user = b"\x02" + c.public(self.vault.user)
        return finalize(self.vault, self.coins, self.outputs, [row[user] for row in self.maps])


def finalize(vault, coins, outputs, users=None, *, recovery=False, spoil=False):
    """A signed transaction over vault coins, by the Normal path or by two recovery keys."""
    sequence = vault.manifest["recovery_timelock"] if recovery else 0xFFFFFFFD
    tx, digests = j.unsigned(vault, coins, [l.txout(*output) for output in outputs], sequence)
    keys = vault.recovery[:2] if recovery else vault.signing_scalars[:3]
    raw = tx[:4] + b"\0\1" + tx[4:-4]
    for index, digest in enumerate(digests):
        signatures = [l.low_s(key, digest) + b"\x01" for key in keys]
        if spoil:
            signatures[-1] = l.low_s(keys[-1], l.hash256(digest)) + b"\x01"
        middle = [b""] if recovery else [users[index] if users else l.low_s(vault.user, digest) + b"\x01", b"\x01"]
        stack = [b"", *signatures, *middle, l.witness(vault)]
        raw += bytes([len(stack)]) + b"".join(l.blob(item) for item in stack)
    return (raw + tx[-4:]).hex()


def limited(largest):
    """Lets no file of a new process grow beyond this size: the write fails there."""
    return largest and (lambda: (signal.signal(signal.SIGXFSZ, signal.SIG_IGN), resource.setrlimit(resource.RLIMIT_FSIZE, (largest, largest))))


class Desk:
    def __init__(self, root, bindir, core, inventory):
        self.root, self.core, self.inventory, self.named = root, core, inventory, 0
        self.operator, self.verifier = bindir / "btc-policy-operator", bindir / "btc-policy-verify"
        self.auth = root / "core.auth"
        c.write_private(self.auth, f"fixture:{core.password}\n")

    def vault(self, *amounts, **options):
        """A new vault with one confirmed coin of each amount."""
        self.named += 1
        folder = self.root / f"vault-{self.named}"
        folder.mkdir()
        vault = c.create(folder, self.inventory, refresh_interval=60, **options)
        vault.folder, vault.script = folder, j.vault_script(vault)
        vault.payee = self.core("deriveaddresses", vault.manifest["hot_allowlist"][0], [3, 3])[0]
        c.write_private(folder / "user.key", vault.user.hex() + "\n")
        coins = []
        for start in range(0, len(amounts), 20):
            coins += [self.core.fund(vault, amount) for amount in amounts[start:start + 20]]
            self.core.mine()
        return vault, coins

    def pay(self, vault, *amounts, padding=0):
        """The coins of one transaction with an output of each amount, in the next block even below dust."""
        core = self.core
        whole = l.txout(sum(amounts) + 1000, vault.script)
        funded = core("fundrawtransaction", (l.le(2, 4) + b"\0\1" + whole + bytes(4)).hex(), {"changePosition": 1}, False, wallet="miner")["hex"]
        # The change stays last. Padding is one unspendable output that makes the transaction longer.
        scripts = [l.txout(amount, vault.script) for amount in amounts]
        if padding:
            scripts.append(bytes(8) + b"\xfe" + l.le(padding, 4) + b"\x6a" * padding)
        split = l.compact(len(scripts) + 1) + b"".join(scripts)
        final = core("signrawtransactionwithwallet", funded.replace((b"\2" + whole).hex(), split.hex()), wallet="miner")["hex"]
        core("generateblock", core("getnewaddress", wallet="miner"), [final])
        txid = core("decoderawtransaction", final)["txid"]
        return [(txid, index, amount) for index, amount in enumerate(amounts)]

    def later(self, seconds):
        """Moves the tip's median time past."""
        self.core("setmocktime", self.core("getblockheader", self.core("getbestblockhash"))["mediantime"] + seconds)
        self.core.mine(11)

    def plan(self, vault, *words, core=None, stdout=subprocess.PIPE, out=None, largest=None, source=None):
        """`largest` is the size of a file at which a write fails."""
        self.named += 1
        out = out or vault.folder / f"out-{self.named}"
        done = subprocess.run([str(part) for part in (
            self.operator, *words, *(source or ("--sealed", vault.sealed)), "--core", f"{j.HOST}:{core.server_port if core else self.core.rpc}",
            "--core-auth", self.auth, "--out", out)], env={}, cwd=vault.folder, stdin=subprocess.DEVNULL, stdout=stdout,
            stderr=subprocess.PIPE, timeout=90, restore_signals=False, preexec_fn=limited(largest))
        done.folder, done.out, done.err = out, (done.stdout or b"").decode(), done.stderr.decode()
        return done

    def ask(self, *words, stdout=subprocess.PIPE, largest=None):
        """A command that takes no output folder."""
        return subprocess.run([self.operator, *words], env={}, cwd=self.root, stdin=subprocess.DEVNULL, stdout=stdout,
                              stderr=subprocess.PIPE, text=True, timeout=90, restore_signals=False, preexec_fn=limited(largest))

    def spend(self, vault, amount, to=None, **options):
        return self.plan(vault, "spend", "plan", "--destination", to or vault.payee, "--amount", amount, **options)

    def refresh(self, vault, **options):
        return self.plan(vault, "refresh", "plan", **options)

    def recover(self, vault, step, *words, core=None, **options):
        """`recover` from the descriptor backup alone."""
        backup = vault.folder / "backup.json"
        if not backup.exists():
            shutil.copyfile(vault.sealed / "descriptor-backup.json", backup)
        if step == "plan" and "--to" not in words:
            words = ("--to", self.core.address, *words)
        return self.plan(vault, "recover", step, *words, core=core, source=("--backup", backup), **options)

    def cold(self, vault, run, *keys):
        """The planned Recovery with the signatures of these recovery keys, in a file beside it."""
        packet = run.folder.with_suffix(".signed")
        shutil.copyfile(run.folder, packet)
        for index in keys:
            key = vault.folder / f"cold-{index}.key"
            if not key.exists():
                c.write_private(key, vault.recovery[index].hex() + "\n")
            done = subprocess.run([self.operator, "test-sign", "--sealed", vault.sealed, "--key", key, "--psbt", packet],
                                  env={}, capture_output=True, timeout=60)
            insist(done.returncode == 0, f"the signer refused a Recovery: {done.stderr}")
        return packet

    def refused(self, run, reason, what, told=None):
        """Exit 1 with this reason, nothing written, and no transaction or block named."""
        insist(run.returncode == 1 and f"refused: {reason}" in run.err and not run.out and not run.folder.exists(),
               f"{what}: exit {run.returncode}: {run.out}{run.err}")
        insist(told is None or (RECONCILE in run.err) is told, f"{what}: the advice to reconcile: {run.err}")
        insist(not re.search(r"[0-9a-f]{64}", run.err), f"{what} named a transaction or a block: {run.err}")

    def signed(self, vault, request, *files):
        """The files after the offline validator displayed the request and the user key signed them."""
        shown = subprocess.run([self.verifier, "validate", vault.sealed, request], env={}, capture_output=True, timeout=60)
        insist(shown.returncode == 0, f"the validator refused a plan: {shown.stdout}{shown.stderr}")
        flags = [part for file in files for part in ("--psbt", file)]
        done = subprocess.run([self.operator, "test-sign", "--sealed", vault.sealed, "--key", vault.folder / "user.key", *flags],
                              env={}, capture_output=True, timeout=60)
        insist(done.returncode == 0, f"the signer refused a plan: {done.stderr}")
        packets = [Packet(vault, file) for file in files]
        for packet in packets:
            parents = [bytes.fromhex(self.core("getrawtransaction", coin[0])) for coin in packet.coins]
            insist([row.get(b"\0") for row in packet.maps] == parents, "a planned input lacks its full previous transaction")
            insist([coin[:2] for coin in packet.coins] == sorted(coin[:2] for coin in packet.coins),
                   "the inputs are not in canonical order")
        return shown.stdout.decode(), packets

    def pair(self, vault, run, amount):
        """The signed Spend and Escape of a plan. Core takes each alone."""
        insist(run.returncode == 0, f"a plan was refused: {run.err}")
        folder = run.folder
        insist({path.name for path in folder.iterdir()} == {"hot.psbt", "escape.psbt", "request.json"}, "the files of a plan")
        shown, (hot, escape) = self.signed(vault, folder / "request.json", folder / "hot.psbt", folder / "escape.psbt")
        insist(run.out.startswith(shown) and "what this display does not show:" in run.out, f"the preview: {run.out}")
        payee = bytes.fromhex(self.core("getaddressinfo", vault.payee, wallet="miner")["scriptPubKey"])
        insist(hot.coins == escape.coins and hot.outputs[0] == (amount, payee) and hot.outputs[1][1] == vault.script
               and [script for _, script in escape.outputs] == [b"\0\x14" + c.hash160(vault.destinations[0].points[1])],
               f"the outputs of a plan: {hot.outputs} {escape.outputs}")
        return hot, escape

    def takes(self, *packets):
        for packet in packets:
            (row,) = self.core("testmempoolaccept", [packet.final()])
            insist(row["allowed"], f"Core does not take a planned transaction: {row}")


def confirms(desk):
    """A planned Spend and its Escape are valid, pay the rate over their own sizes and the Spend confirms.
    Its change is then required while it is unconfirmed, and while that payment is resident none is planned."""
    vault, coins = desk.vault(30_000_000, 60_000_000, 350)
    core = desk.core
    with Proxy(core, lambda *_: None) as proxy:
        run = desk.spend(vault, 20_000_000, core=proxy)
        hot, escape = desk.pair(vault, run, 20_000_000)
        insist({name for name, _ in proxy.calls} <= METHODS, f"a call outside the closed set: {proxy.calls}")
        rows = {name: proxy.count(name) for name in ("gettxout", "getrawtransaction", "getblockheader")}
        insist(rows == {"gettxout": 6, "getrawtransaction": 3, "getblockheader": 7}, f"the reads of one bracket: {rows}")
        insist(all(params[2] is True for name, params in proxy.calls if name == "gettxout"), "a coin read without the mempool")
    insist({coin[2] for coin in hot.coins} == {30_000_000, 60_000_000}, f"the chosen coins: {hot.coins}")
    insist("Left out: 1 mature coin(s), 350 sat. Immature: 0 coin(s), 0 sat." in run.out and ONCE not in run.out and
           "read individually" in run.out and "parent gone" not in run.out and "standalone and pays" in run.out, f"the notice: {run.out}")
    insist((hot.fee, escape.fee) == (RATE * size(2, bytes(22), bytes(34)), RATE * size(2, bytes(22))),
           f"the fees: {hot.fee} {escape.fee}")
    desk.takes(hot, escape)

    core("sendrawtransaction", hot.final())
    run = desk.spend(vault, 10_000_000)
    child, sweep = desk.pair(vault, run, 10_000_000)
    insist(ONCE in run.out and "parent gone" in run.out and "One pending parent only" in run.out, f"the notice: {run.out}")
    desk.takes(child, sweep)
    core("sendrawtransaction", child.final())
    desk.refused(desk.spend(vault, 10_000_000), "vault coin unavailable", "a payment over pending change", told=True)
    desk.refused(desk.refresh(vault), "a confirmed coin of the vault is not unspent", "a refresh beside a payment", told=True)
    core.mine()
    insist(core.confirmed(hot.txid) and core.confirmed(child.txid), "a planned payment did not confirm")
    run = desk.spend(vault, 5_000_000)
    insist(run.returncode == 0 and ONCE not in run.out, f"a plan after the confirmations: {run.err}")


def unsupported(desk):
    """A coin that another transaction of the vault's own quorum spends in the mempool is never left out."""
    vault, coins = desk.vault(40_000_000, 30_000_000)
    other = (1_000_000, j.wpkh(vault.destinations[1]))
    two = [(20_000_000, vault.script), (18_000_000, vault.script), other]
    desk.core("sendrawtransaction", finalize(vault, coins[:1], two))
    desk.refused(desk.spend(vault, 1_000_000), "unsupported unconfirmed vault shape", "two vault outputs", told=True)
    vault, coins = desk.vault(40_000_000, 30_000_000)
    desk.core("sendrawtransaction", finalize(vault, coins[:1], [(39_900_000, other[1])]))
    desk.refused(desk.spend(vault, 1_000_000), "unsupported unconfirmed vault shape", "a sweep out of the vault", told=True)
    vault, coins = desk.vault(40_000_000, 30_000_000, 20_000_000)
    for coin in coins[:2]:
        desk.core("sendrawtransaction", finalize(vault, [coin], [(coin[2] - 1_010_000, vault.script), other]))
    desk.refused(desk.spend(vault, 1_000_000), "vault coin unavailable", "a second pending parent", told=True)


def altered(desk):
    """Bitcoin Core's replies are evidence, and one that does not hold refuses the whole Spend."""
    vault, coins = desk.vault(40_000_000, 30_000_000)
    first = min(coins)

    def case(what, rule, reason, told, run=None):
        with Proxy(desk.core, rule) as proxy:
            desk.refused((run or desk.spend)(vault, *(() if run else (1_000_000,)), core=proxy), reason, what, told)
            return proxy

    def coin(method, params):
        return method == "gettxout" and params[:2] == list(first[:2])

    def gone(at):
        return lambda method, params, data, nth: answer(b"null") if coin(method, params) and nth == at else None

    case("a coin gone with no spender", gone(0), "vault coin unavailable", True)
    case("a coin gone at the close", gone(1), "vault coin unavailable", True)
    refresh = "a confirmed coin of the vault is not unspent"
    case("a refresh with a coin gone", gone(0), refresh, True, desk.refresh)
    case("a refresh with a coin gone at the close", gone(1), refresh, True, desk.refresh)
    inconsistent = "unconfirmed vault evidence inconsistent"
    amount = f"0.{first[2]:08d}".encode()
    for nth in (0, 1):
        case(f"another value at read {nth}", lambda method, params, data, now, nth=nth: data.replace(amount, b"0.29999999")
             if coin(method, params) and now == nth else None, inconsistent, False)
    case("a coin read at no confirmations", lambda method, params, data, _: re.sub(rb'"confirmations":\d+', b'"confirmations":0', data)
         if coin(method, params) else None, inconsistent, False)
    stranger = desk.core("getrawtransaction", coins[0][0] if first is coins[1] else coins[1][0]).encode()
    case("another creating transaction", lambda method, params, data, _: answer(b'"' + stranger + b'"')
         if method == "getrawtransaction" and params[0] == first[0] else None, inconsistent, False)
    case("a header off the active chain", lambda method, params, data, _: re.sub(rb'"confirmations":\d+', b'"confirmations":-1', data)
         if method == "getblockheader" else None, inconsistent, False)
    proxy = case("another network", lambda method, _params, data, _: data.replace(b'"chain":"regtest"', b'"chain":"main"')
                 if method == "getblockchaininfo" else None, "this Bitcoin Core does not serve the network of the sealed set", False)
    insist(len(proxy.calls) == 1, f"another network was read on: {proxy.calls}")

    def crowd(method, params, data, _):
        if method == "scantxoutset" and params[0] == "start":
            head, row = re.fullmatch(rb'(.*"unspents":\[)(\{.*?\})[,\]].*', data.strip(), re.S).groups()
            rows = [re.sub(rb'"vout":\d+', b'"vout":%d' % index, row) for index in range(1025)]
            return head + b",".join(rows) + b']},"id":0}]'
        return None

    proxy = case("1025 coins", crowd, "composition budget exhausted: 1024 inventory rows", False)
    insist(not proxy.count("gettxout") and not proxy.count("getrawtransaction"), "a coin was read past the budget of rows")


def parents(desk):
    """The parent of pending change is proved from its own bytes at the bracket's tip."""
    vault, coins = desk.vault(40_000_000, 30_000_000)
    outputs = [(38_500_000, j.wpkh(vault.destinations[1])), (490_000, vault.script)]
    coin = max(coins, key=lambda row: row[2])
    raw = finalize(vault, [coin], outputs)
    txid = desk.core("sendrawtransaction", raw)
    hot, escape = desk.pair(vault, desk.spend(vault, 1_000_000), 1_000_000)
    insist((txid, 1) in [point[:2] for point in hot.coins], "a small unconfirmed change was left out")
    desk.takes(hot, escape)

    def case(what, rule, reason):
        with Proxy(desk.core, rule) as proxy:
            desk.refused(desk.spend(vault, 1_000_000, core=proxy), reason, what, told=True)
            return proxy

    def lookup(change):
        return lambda method, _params, data, _: change(data) if method == "gettxspendingprevout" else None

    def leaf(change):
        return lambda method, params, data, _: change(data) if method == "gettxout" and params[0] == txid else None

    unproved = "unconfirmed vault authority not proved"
    spoiled = finalize(vault, [coin], outputs, spoil=True)
    case("one signature over another digest", lookup(lambda data: data.replace(raw.encode(), spoiled.encode())), unproved)
    case("another txid", lookup(lambda data: data.replace(f'"spendingtxid":"{txid}"'.encode(), b'"spendingtxid":"' + b"ab" * 32 + b'"')),
         unproved)
    malformed = "Bitcoin Core gettxspendingprevout failed: a reply outside its shape"
    case("half a spender", lookup(lambda data: re.sub(rb'"spendingtxid":"[0-9a-f]+",', b"", data)), malformed)
    case("a spender that does not decode", lookup(lambda data: data.replace(raw.encode(), raw[:-2].encode())), malformed)
    case("a confirmed spender", lookup(lambda data: data.replace(b'"spendingtxid"', b'"blockhash":"00","spendingtxid"')), malformed)
    case("no spender", lookup(lambda data: re.sub(rb',"spendingtxid":.*?\}', b"}", data)), "vault coin unavailable")
    case("no change output", leaf(lambda _: answer(b"null")), "vault coin unavailable")
    case("a confirmed change output", leaf(lambda data: data.replace(b'"confirmations":0', b'"confirmations":1')),
         "unconfirmed vault evidence inconsistent")
    proxy = case("a change output at another tip", leaf(lambda data: re.sub(rb'"bestblock":"[0-9a-f]+"', b'"bestblock":"' + b"cd" * 32 + b'"', data)),
                 "unconfirmed vault view changed")
    insist(proxy.count("gettxspendingprevout") == 3, "the brackets at one tip are not three")

    # The parent confirms while a bracket is open: the next one finds an ordinary coin, and reads no null.
    def confirm(method, _params, _data, nth):
        if method == "gettxspendingprevout" and nth == 0:
            desk.core.mine()

    with Proxy(desk.core, confirm) as proxy:
        run = desk.spend(vault, 45_000_000, core=proxy)
        desk.refused(run, "the payment cannot be funded", "a payment over the funds after a parent confirmed", told=False)
        insist("that check is discarded" in run.err, f"a parent that confirmed: {run.err}")
    run = desk.spend(vault, 1_000_000)
    insist(run.returncode == 0 and ONCE not in run.out, f"a plan after a parent confirmed: {run.err}")
    insist("The parent" not in run.out and "After the parent confirms" not in run.out, f"item 17 with no coin left out: {run.out}")


def replies(desk):
    """A reply of Bitcoin Core is complete with the length that it declares, on a connection that stays open."""
    vault, _ = desk.vault()
    body = answer(b'{"chain":"regtest","initialblockdownload":true}')
    head = b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n" % len(body)
    whole, lost, shape = head + b"\r\n" + body, "no connection, or it was lost", "no usable HTTP reply"
    done = "Bitcoin Core is still in its initial block download"
    for what, first, later, reason in (
            ("a whole reply", whole, b"", done), ("bytes in the same read", whole + b"[]", b"", done),
            ("bytes in a later read", whole, b"[]", done), ("a reply without its last byte", whole[:-1], b"", lost),
            ("a second length", head + b"content-LENGTH: %d\r\n\r\n" % len(body) + body, b"", shape),
            ("a transfer encoding", head + b"transfer-ENCODING: identity\r\n\r\n" + body, b"", shape)):
        closed = []

        def serve():
            with server.accept()[0] as link:
                while not link.recv(65536).endswith(b"}]"):
                    pass
                link.sendall(first)
                link.settimeout(1)
                try:
                    if later:
                        time.sleep(0.05)
                        link.sendall(later)
                    closed.append(link.recv(1) == b"")
                except ConnectionError:
                    closed.append(True)
                except TimeoutError:
                    closed.append(False)

        with socket.create_server((j.HOST, 0)) as server:
            worker = threading.Thread(target=serve, daemon=True)
            worker.start()
            run = desk.refresh(vault, core=SimpleNamespace(server_port=server.getsockname()[1]))
            worker.join(10)
        insist(run.returncode == 1 and reason in run.err and closed == [reason != lost], f"a reply of Bitcoin Core: {what}: {closed} {run.err}")


def coverage(desk):
    """The Escape covers every known coin or nothing is planned, and each outcome has its own reason."""
    immature = "Immature coinbase value: "
    vault, _ = desk.vault(100_000)
    desk.refused(desk.spend(vault, 99_900), "the payment cannot be funded. " + immature + "0 sat", "a payment over the funds", False)
    # Each small coin counts for 350 sat in the floor, and brings less than half of it at the lowest rate.
    vault, _ = desk.vault(100_000, *[350] * 40)
    desk.refused(desk.spend(vault, 10_000), "this search found no covering set. " + immature + "0 sat", "a vault of dust", False)
    vault, _ = desk.vault(100_000_000)
    desk.refused(desk.spend(vault, 50_000_000), "Hot charge 500", "a fee over the Hot limit", False)
    script = desk.core("deriveaddresses", vault.manifest["vault_descriptor"])[0]
    desk.core("generatetoaddress", 1, script)
    height = desk.core("getblockcount")
    young = desk.core("getblockstats", height)["subsidy"]
    desk.refused(desk.spend(vault, 1_000_000), f"no covering set exists. {immature}{young} sat, all mature at tip height {height + 99}",
                 "a new coinbase over the floor", False)
    only, _ = desk.vault()
    desk.core("generatetoaddress", 1, desk.core("deriveaddresses", only.manifest["vault_descriptor"])[0])
    desk.refused(desk.spend(only, 1_000_000), "the payment cannot be funded", "a vault of one new coinbase", False)
    run = desk.refresh(only)
    insist(run.returncode == 0 and run.out == "nothing is eligible for a refresh: 1 coin(s) held back\n" and
           not run.folder.exists(), f"a refresh over one new coinbase: {run.out}{run.err}")

    # The mempool asks ten times the sealed floor: the small vault's Escape can only go out with a child.
    vault, _ = desk.vault(40_000)
    pool = b'{"mempoolminfee":0.00010000,"minrelaytxfee":0.00002000,"incrementalrelayfee":0.00001000}'
    rule = lambda method, *_: {"getmempoolinfo": answer(pool), "estimatesmartfee": answer(b'{"blocks":6}')}.get(method)
    with Proxy(desk.core, rule) as proxy:
        run = desk.spend(vault, 10_000, core=proxy)
        hot, escape = desk.pair(vault, run, 10_000)
        parent = size(1, bytes(22))
        child = 10 * (parent + 122) - parent
        insist((hot.fee, escape.fee) == (10 * size(1, bytes(22), bytes(34)), parent) and
               f"This Escape is CPFP and pays {parent} sat; its child needs about {child} sat." in run.out,
               f"an Escape for a child: {hot.fee} {escape.fee} {run.out}")


    # On mainnet nobody pays for a child, so there the same vault plans nothing.
    made = h.Desk(desk.root / "mainnet", desk.operator, desk.verifier, next(row for row in h.VAULTS if row["network"] == "bitcoin"))
    made.root.mkdir()
    vault = SimpleNamespace(folder=made.root, sealed=made.make(made.spec(option=False))[0] / "sealed",
                            payee=mainnet_address(c.public(c.child(made.hot.secret, made.hot.chain, 0)[0])))
    desk.core("sendtoaddress", *desk.core("deriveaddresses", (vault.sealed / "descriptor.txt").read_text().strip()), 0.0004, wallet="miner")
    desk.core.mine()
    served = lambda method, params, data, more: data.replace(b'"chain":"regtest"', b'"chain":"main"') if method == "getblockchaininfo" else rule(method)
    with Proxy(desk.core, served) as proxy:
        desk.refused(desk.spend(vault, 10_000, core=proxy), "this search found no covering set", "an Escape for a child on mainnet", False)


def early(desk):
    """What needs no chain is refused before any call, and a preview that nobody can read writes nothing."""
    vault, _ = desk.vault(40_000_000)
    main = "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4"
    beyond = desk.core("deriveaddresses", vault.manifest["hot_allowlist"][0], [9, 9])[0]
    escape = desk.core("deriveaddresses", vault.manifest["escape_descriptor"], [0, 0])[0]
    taken = vault.folder / "taken"
    taken.mkdir()
    with Proxy(desk.core, lambda *_: None) as proxy:
        for what, amount, options, reason in (
                ("another network's address", 1_000_000, {"to": main}, "--destination is no address"),
                ("an index past the last", 1_000_000, {"to": beyond}, "--destination is no address"),
                ("the escape wallet", 1_000_000, {"to": escape}, "--destination is no address"),
                ("a zero amount", 0, {}, "--amount 0 is below"), ("dust", 293, {}, "--amount 293 is below"),
                ("the Hot limit", 50_000_001, {}, "--amount 50000001 is above hot_max_per_tx")):
            desk.refused(desk.spend(vault, amount, core=proxy, **options), reason, what)
        for words in (("spend", "plan", "--destination", vault.payee, "--amount", 1_000_000), ("refresh", "plan")):
            run = desk.plan(vault, *words, core=proxy, out=taken)
            insist(run.returncode == 1 and "exists already" in run.err and not any(taken.iterdir()), f"an old folder: {run.err}")
            run = desk.plan(vault, *words, "--fee", 1000, core=proxy)
            insist(run.returncode == 2 and "unknown option --fee" in run.err, f"an old flag: {run.err}")
        for folder in (vault.folder / "absent" / "out", Path("/proc/out")):
            desk.refused(desk.spend(vault, 1_000_000, core=proxy, out=folder), f"cannot make the new folder {folder}", "a folder in no place")
        insist(not proxy.calls, f"a refusal that needs no chain read it: {proxy.calls}")
    with open("/dev/full", "wb") as full:
        run = desk.spend(vault, 1_000_000, stdout=full)
    insist(run.returncode == 1 and "the preview could not be written" in run.err and not run.folder.exists(),
           f"a lost preview left its files: {run.err}")
    run = desk.spend(vault, 1_000_000, to=vault.payee.upper())
    insist(run.returncode == 0, f"an address in capitals: {run.err}")
    run = desk.spend(vault, 1_000_000, largest=(run.folder / "request.json").stat().st_size - 1)
    insist(run.returncode == 1 and "cannot write" in run.err and not run.folder.exists(), f"a failed write left its files: {run.returncode} {run.err}")
    shown = subprocess.run([desk.operator, "spend", "plan", "--help"], env={}, capture_output=True, text=True, timeout=30)
    listed = re.findall(r"^  (\d+\. .*)$", shown.stdout, re.M)
    guide = " ".join((Path(__file__).resolve().parents[2] / "docs/operator-guide.md").read_text(encoding="utf-8").split())
    insist(shown.returncode == 0 and "--destination ADDRESS" in shown.stdout and len(listed) == 19 and
           all(item in guide for item in listed), f"the help and the guide differ on what a display cannot show: {shown}")


def refreshes(desk):
    """Every coin of a sufficient age goes out in batches of 24 by age, and the others are only counted."""
    vault, _ = desk.vault()
    core, start = desk.core, int(time.time()) + 100
    coins = {}
    try:
        for step in range(28):
            core("setmocktime", start + 40 * step)
            coin = core.fund(vault, 100_000 + 1000 * step)
            core.mine()
            coins[coin[:2]] = coin
        tip = core("getblockheader", core("getbestblockhash"))["mediantime"]
        born = {point: core("getblockheader", core("getrawtransaction", point[0], True)["blockhash"])["mediantime"] for point in coins}
        # A minute of interval and as much margin; blocks 40 s apart put one coin on the limit itself.
        ready = sorted((point for point in coins if tip - born[point] >= 120), key=lambda point: (born[point], point))
        insist(any(tip - when == 120 for when in born.values()) and len(ready) > 24, f"the ages of the coins: {tip} {born}")
        rate = core.rate()
        run = desk.refresh(vault)
        insist(run.returncode == 0 and f"{28 - len(ready)} coin(s) held back" in run.out, f"a refresh: {run.out}{run.err}")
        batches = []
        for number in (1, 2):
            folder = run.folder / f"batch-{number}"
            _, (packet,) = desk.signed(vault, folder / "request.json", folder / "refresh.psbt")
            batches.append(packet)
            count = len(packet.coins)
            insist(packet.outputs == [(packet.funds - rate * size(count, vault.script), vault.script)], "a batch's one output")
        insist(len(list(run.folder.iterdir())) == 2 and [{coin[:2] for coin in batch.coins} for batch in batches] ==
               [set(ready[:24]), set(ready[24:])], "the batches are not filled by age")
        desk.takes(*batches)
        for batch in batches:
            core("sendrawtransaction", batch.final())
        core.mine()
        insist(all(core.confirmed(batch.txid) for batch in batches), "a batch did not confirm")
        vault, _ = desk.vault(100_000, 200_000)
        run = desk.refresh(vault)
        insist(run.returncode == 0 and run.out == "nothing is eligible for a refresh: 2 coin(s) held back\n" and
               not run.folder.exists(), f"a refresh with nothing to do: {run.out}{run.err}")
    finally:
        core("setmocktime", 0)


def set_aside(desk):
    """A batch that no guardian could release stays behind whole, and every other batch goes out as it was."""
    core = desk.core
    lock = 4194304 + 4  # 2048 s
    try:
        vault, _ = desk.vault(recovery_lock=lock)
        desk.pay(vault, *[546] * 23, 20_000)
        born = core("getblockheader", core("getblockhash", core("getblockcount") - 1))["mediantime"]
        desk.later(200)
        fee = RATE * size(24, vault.script)
        report = (f"batch-1 set aside: 24 coin(s), {23 * 546 + 20_000} sat, earliest maturity at median time past {born + 2048}: "
                  f"its fee of {fee} sat is above a tenth of it\n")
        run = desk.refresh(vault)
        insist(run.returncode == 1 and "refused: every batch was set aside: nothing was written" in run.err and
               run.out == report + "0 coin(s) held back\n" and not run.folder.exists() and "WARNING" not in run.err,
               f"a refresh with nothing to release: {run.out}{run.err}")
        coins = desk.pay(vault, *[100_000 + 1000 * step for step in range(30)])
        desk.later(1600)
        run = desk.refresh(vault)
        insist(run.returncode == 0 and report in run.out and {path.name for path in run.folder.iterdir()} == {"batch-2", "batch-3"},
               f"the batches after one set aside: {run.out}{run.err}")
        insist("WARNING: batch-1 holds a coin past 5/6 of its Recovery timelock" in run.err, f"an old coin left behind: {run.err}")
        batches = []
        for number, count in ((2, 24), (3, 6)):
            folder = run.folder / f"batch-{number}"
            _, (packet,) = desk.signed(vault, folder / "request.json", folder / "refresh.psbt")
            insist(f"batch-{number}/refresh.psbt {packet.txid} {count} input(s), fee {packet.fee} sat at {RATE} sat/vB\n" in run.out,
                   f"the fee of a batch: {run.out}")
            batches.append(packet)
        insist({coin[:2] for batch in batches for coin in batch.coins} == {coin[:2] for coin in coins}, "a batch changed beside one set aside")
        desk.takes(*batches)

        # One creating transaction of 1272 deposits takes over 64 MiB, counted once for each of them.
        vault, _ = desk.vault()
        desk.pay(vault, *[546] * 1272)
        desk.later(100)
        desk.pay(vault, 1_000_000)
        desk.later(200)
        run = desk.refresh(vault)
        insist(run.returncode == 0 and run.out.count("set aside: 24 coin(s), 13104 sat") == 53 and
               [path.name for path in run.folder.iterdir()] == ["batch-54"], f"a crowd of deposits: {run.out[-900:]}{run.err}")

        # Without a fee one coin can be below the dust threshold, and a floor can be above the sealed cap.
        def floors(rate):
            pool = b'{"mempoolminfee":%s,"minrelaytxfee":0.00000000,"incrementalrelayfee":0.00000000}' % rate
            return lambda method, *_: {"getmempoolinfo": answer(pool), "estimatesmartfee": answer(b'{"blocks":6}')}.get(method)

        vault, _ = desk.vault()
        desk.pay(vault, 300)
        desk.later(200)
        with Proxy(core, floors(b"0.00000000")) as proxy:
            run = desk.refresh(vault, core=proxy)
        insist(run.returncode == 1 and "its one output is below the dust threshold" in run.out, f"an output below dust: {run.out}{run.err}")
        vault, _ = desk.vault()
        desk.pay(vault, 1_000_000)
        desk.later(200)
        with Proxy(core, floors(b"0.00101000")) as proxy:
            run = desk.refresh(vault, core=proxy)
        insist(run.returncode == 0 and f"fee {100 * size(1, vault.script)} sat at 100 sat/vB" in run.out and
               "WARNING: refresh_max_feerate 100 sat/vB is below this Bitcoin Core's floor of 101 sat/vB: "
               "this backend may take no batch of the plan until the floor falls" in run.err, f"a cap below the floor: {run.out}{run.err}")
    finally:
        core("setmocktime", 0)


def recovery_size(inputs):
    """CHN-34 at 3-of-5, to one output of 22 bytes."""
    return (4 * (8 + 1 + 41 * inputs + 1 + 31) + 2 + 474 * inputs + 3) // 4


def recovers(desk):
    """The descriptor backup, two cold keys and a chain view move a coin, and a repeated finalize finds its own transaction."""
    core, lock = desk.core, 4194304 + 1  # 512 s
    try:
        vault, _ = desk.vault(recovery_lock=lock)
        ((txid, vout, amount),) = desk.pay(vault, 1_000_000)
        run = desk.recover(vault, "plan")
        insist(run.returncode == 1 and run.out.startswith("tip height ") and f"coin {txid}:{vout} {amount} sat: spendable at " in run.out and
               "s after the tip's" in run.out and "1 of 1 coin(s) cannot move yet" in run.err and "No set of these coins" in run.err and
               not run.folder.exists(), f"an immature Recovery: {run.out}{run.err}")
        desk.later(700)

        # The fee, with where it came from and the two warnings.
        fee, low, high = RATE * recovery_size(1), "is below this Bitcoin Core's floor", "is above a tenth of the coins spent"
        estimate = lambda method, *_: answer(b'{"feerate":0.00005000,"blocks":6}') if method == "estimatesmartfee" else None
        with Proxy(core, estimate) as proxy:
            for words, backend, paid, origin, said in (
                    ((), None, fee, "the backend's floors alone", ()), ((), proxy, 5 * recovery_size(1), "the backend's estimate", ()),
                    (("--fee", 200_000), None, 200_000, "--fee", (high,)), (("--fee", 10), None, 10, "--fee", (low,))):
                run = desk.recover(vault, "plan", *words, core=backend)
                rate, share = (f"{part // 100}.{part % 100:02}" for part in (100 * paid // recovery_size(1), paid // 100))
                shown = f"fee {paid} sat, {rate} sat/vB over {recovery_size(1)} vB, {share}% of the coins spent, from {origin}\n"
                insist(run.returncode == 0 and shown in run.out and [text for text in (high, low) if text in run.err] == list(said),
                       f"the fee of a Recovery: {shown}{run.out}{run.err}")
        # `OPR-36`: a backend whose estimate fails refuses every plan but a Recovery with a whole fee.
        with Proxy(core, unestimated) as proxy:
            for run in (desk.recover(vault, "plan", core=proxy), desk.spend(vault, 500_000, core=proxy), desk.refresh(vault, core=proxy)):
                insist(run.returncode == 1 and "Bitcoin Core estimatesmartfee failed: " in run.err and not run.folder.exists(),
                       f"a plan without a fee estimate: {run.out}{run.err}")
            blind = desk.recover(vault, "plan", "--fee", fee, core=proxy)
            insist(blind.returncode == 0 and "The floors of its mempool are unknown" in blind.err and f"fee {fee} sat, " in blind.out,
                   f"a Recovery with --fee and no fee estimate: {blind.out}{blind.err}")
            run = desk.recover(vault, "finalize", "--psbt", desk.cold(vault, blind, 0, 2), core=proxy)
            insist(run.returncode == 0 and "accepted by Bitcoin Core's mempool test" in run.out,
                   f"finalize without a fee estimate: {run.out}{run.err}")
        run = desk.recover(vault, "plan", "--fee", 999_900)
        insist(run.returncode == 1 and "too little for a 999900 sat fee" in run.err and "--fee SATS sets another fee" in run.err and
               not run.folder.exists(), f"a fee that leaves dust: {run.err}")

        # The program itself reads the address, before any call. Core then reads the script as that address.
        legacy, nested, taproot = (core("getnewaddress", "", kind, wallet="miner") for kind in ("legacy", "p2sh-segwit", "bech32m"))
        with Proxy(core, lambda *_: None) as proxy:
            for address in (legacy, nested, taproot, core.address, core.address.upper()):
                run = desk.recover(vault, "plan", "--to", address, core=proxy)
                insist(run.returncode == 0, f"a Recovery to {address}: {run.err}")
                (output,) = core("decodepsbt", run.folder.read_text().strip())["tx"]["vout"]
                shown = output["scriptPubKey"]["address"]
                insist(shown == (address.lower() if address.isupper() else address), f"a Recovery pays another address than it was told: {address} {shown}")
            insist("validateaddress" not in [name for name, _ in proxy.calls], "a Recovery that asks its backend for the script")
        with Proxy(core, lambda *_: None) as proxy:
            other = "q" if core.address[-1] != "q" else "p"
            for address in (core.address[:-1] + other, legacy[:-1] + ("1" if legacy[-1] != "1" else "2"), core.address.capitalize(),
                            "tb1qw508d6qejxtdg4y5r3zarvary0c5xw7kxpjzsx", "bcrt1pfeesnyr2tx", "bcrt1", "", "1" * 91):
                run = desk.recover(vault, "plan", "--to", address, core=proxy)
                insist(run.returncode == 1 and "--to is no address on regtest" in run.err and not proxy.calls and not run.folder.exists(),
                       f"a Recovery to no address: {address!r} {proxy.calls} {run.out}{run.err}")

        # What finalize takes.
        plan = desk.recover(vault, "plan")
        packet = desk.cold(vault, plan, 0)
        run = desk.recover(vault, "finalize", "--psbt", packet)
        insist("input 0 carries 1 valid recovery signature(s); Recovery needs 2" in run.err, f"one cold key: {run.err}")
        packet = desk.cold(vault, plan, 0, 2)
        raw = base64.b64decode(packet.read_text())
        (row,) = Packet(vault, packet).maps
        signature = row[b"\x02" + c.public(vault.recovery[2])]
        r, s = c.utils.decode_dss_signature(signature[:-1])
        high_s = c.utils.encode_dss_signature(r, c.ORDER - s) + b"\x01"
        altered = {"a high S": raw.replace(l.blob(signature), l.blob(high_s)),
                   "no previous transaction": raw.replace(b"\1\0" + l.blob(row[b"\0"]), b"")}
        for (what, data), reason in zip(altered.items(), ("carries 1 valid recovery", "an input lacks its full previous transaction")):
            insist(data != raw, f"nothing was altered: {what}")
            file = vault.folder / "altered.psbt"
            file.write_bytes(data)
            run = desk.recover(vault, "finalize", "--psbt", file)
            insist(run.returncode == 1 and reason in run.err and not run.folder.exists(), f"finalize took {what}: {run.out}{run.err}")
        run = desk.recover(vault, "finalize", "--psbt", packet, "--broadcast", "no")
        insist(run.returncode == 2 and "\nUsage: " in run.err, f"another word for --broadcast: {run.err}")

        # Another network's backend, and a backup that names none it could be.
        backup = vault.folder / "backup.json"
        right = backup.read_text()
        for network, reason, calls in (("signet", "this Bitcoin Core does not serve the network", 1),
                                       ("testnet4", "names no known network", 0), ("", "it names no network", 0)):
            backup.write_text(right.replace('"regtest"', json.dumps(network)))
            for step, words in (("plan", ("--to", legacy)), ("finalize", ("--psbt", packet, "--broadcast", "yes"))):
                with Proxy(core, lambda *_: None) as proxy:
                    run = desk.recover(vault, step, *words, core=proxy)
                insist(run.returncode == 1 and reason in run.err and [name for name, _ in proxy.calls] == ["getblockchaininfo"] * calls,
                       f"a backup of the network {network!r}: {proxy.calls} {run.err}")
        backup.write_text(right)

        # The binary form, then a broadcast whose answer is lost.
        packet.write_bytes(raw)
        checked = desk.recover(vault, "finalize", "--psbt", packet)
        insist(checked.returncode == 0 and "not sent without --broadcast yes" in checked.out and f"fee {fee} sat, " in checked.out and
               not core("getrawmempool"), f"a Recovery that is only checked: {checked.out}{checked.err}")
        final = checked.folder.read_text()
        run = desk.recover(vault, "finalize", "--psbt", packet, out=checked.folder)
        insist(run.returncode == 1 and "cannot make the new file" in run.err, f"an --out that is there: {run.err}")
        txid = core("decoderawtransaction", final.strip())["txid"]
        with Proxy(core, lambda method, *_: b"[]" if method == "sendrawtransaction" else None) as proxy:
            run = desk.recover(vault, "finalize", "--psbt", packet, "--broadcast", "yes", core=proxy)
        insist(run.returncode == 1 and "It may have been sent" in run.err and run.folder.read_text() == final and
               core("getrawmempool") == [txid], f"a broadcast without its answer: {run.out}{run.err}")
        for found in ("Bitcoin Core's mempool holds it already", "in Bitcoin Core's chain already, with 1 confirmation(s)"):
            with Proxy(core, lambda *_: None) as proxy:
                run = desk.recover(vault, "finalize", "--psbt", packet, "--broadcast", "yes", core=proxy)
            insist(run.returncode == 0 and f"{found}: this run sent nothing" in run.out and run.folder.read_text() == final and
                   not proxy.count("sendrawtransaction"), f"a repeated finalize: {run.out}{run.err}")
            core.mine()
    finally:
        core("setmocktime", 0)


def offered(run):
    return run.err.rpartition("These can be recovered now: ")[2].split()[1::2]


def names(coins):
    return [f"{txid}:{vout}" for txid, vout, _ in coins]


def named(coins):
    return [word for coin in coins for word in ("--coin", coin)]


def recovers_some(desk):
    """Every coin is reported before any limit, and a refusal names coins that can be recovered now."""
    core, lock = desk.core, 4194304 + 1
    try:
        vault, _ = desk.vault(recovery_lock=lock)
        old = desk.pay(vault, 1_000_000)
        desk.later(700)
        crowd = desk.pay(vault, *[1000] * 1250)
        run = desk.recover(vault, "plan")
        insist(run.returncode == 1 and all(f"coin {name} " in run.out for name in names(old + crowd)) and
               "1250 of 1251 coin(s) cannot move yet" in run.err and offered(run) == names(old), f"young coins beside an old one: {run.err}")
        plan = desk.recover(vault, "plan", *named(offered(run)))
        insist(plan.returncode == 0, f"the coins that were offered: {plan.err}")
        sent = desk.recover(vault, "finalize", "--psbt", desk.cold(vault, plan, 1, 2), "--broadcast", "yes")
        core.mine()
        insist(sent.returncode == 0 and core.confirmed(sent.out.split()[-1]), f"the Recovery of an old coin: {sent.out}{sent.err}")

    finally:
        core("setmocktime", 0)


def recovers_long(desk):
    """The previous transactions bound a Recovery too, and a fee can leave no set of coins at all."""
    core, lock = desk.core, 4194304 + 1
    try:
        # 600 coins of one long transaction are few virtual bytes and too many bytes of previous transactions.
        vault, _ = desk.vault(recovery_lock=lock)
        coins = desk.pay(vault, *[2000] * 600, padding=94_000)
        desk.later(700)
        run = desk.recover(vault, "plan")
        length = len(core("getrawtransaction", coins[0][0])) // 2
        insist(run.returncode == 1 and run.out.count("\ncoin ") == 600 and recovery_size(600) < 100_000 and length * 600 > 1 << 26 and
               f"with {length * 600} bytes of previous transactions" in run.err and len(offered(run)) == (1 << 26) // length,
               f"coins of one long transaction: {run.err[:900]}")
        plan = desk.recover(vault, "plan", *named(offered(run)))
        insist(plan.returncode == 0, f"the many coins that were offered: {plan.err}")

        # With --fee no coin is measured alone. Without it a coin can be worth its input and still no Recovery.
        vault, _ = desk.vault(recovery_lock=lock)
        coins = desk.pay(vault, 400, 2000)
        desk.later(700)
        desk.pay(vault, 5000)
        run = desk.recover(vault, "plan", "--fee", 2000)
        insist(run.returncode == 1 and offered(run) == names(coins[::-1]), f"two coins that pay one fee: {run.err}")
        vault, _ = desk.vault(recovery_lock=lock)
        desk.pay(vault, 600)
        desk.later(700)
        run = desk.recover(vault, "plan")
        insist(run.returncode == 1 and "No set of these coins can be recovered now at this fee" in run.err, f"one coin too small: {run.err}")
    finally:
        core("setmocktime", 0)


def devices(desk):
    """The plans of a vault with a wallet policy file name the keys that sign, and change nothing else.
    The vault has the keys and the lock of a published one, so its fields are the published values (OPR-94)."""
    core, row = desk.core, next(vault for vault in h.VAULTS if vault["network"] == "signet")
    user, cold, guardians = h.people(row)
    vault, coins = desk.vault(40_000_000, 30_000_000, spawn=lambda index, *_: guardians[index], recovery_lock=row["recovery_timelock"],
                              people=[account.definite for account in (user, *cold)])
    insist(vault.manifest["vault_descriptor"] == row["vault_descriptor"], "the vault is not the published one")
    policy, own, theirs = vault.sealed / h.POLICY, h.hints(row["user"]), h.hints(*row["recovery"])
    spend = lambda **options: desk.spend(vault, 20_000_000, **options)
    refresh = lambda **options: desk.refresh(vault, **options)
    recover = lambda *words, **options: desk.recover(vault, "plan", *words, **options)
    sealed = lambda **options: desk.plan(vault, "recover", "plan", "--to", core.address, **options)
    named = lambda **options: recover("--wallet-policy", policy, **options)

    def files(run):
        insist(run.returncode == 0, f"a plan of a vault with a wallet policy was refused: {run.err}")
        paths = sorted(run.folder.rglob("*.psbt")) if run.folder.is_dir() else [run.folder]
        return [path.read_text() for path in paths]

    try:
        core("setmocktime", int(time.time()) + (row["recovery_timelock"] & 0xFFFF) * 512 + 100_000)
        core.mine(11)
        plain = [files(plan()) for plan in (spend, refresh, recover)]
        insist(not any(key[:1] == b"\x06" for texts in plain for text in texts for key in j.psbt_maps(text)[1][0]),
               "a plan of a vault without a wallet policy has a derivation field")
        policy.write_text(row["wallet_policy_json"])
        # CNF-187: only Recovery goes on with a file that the index does not name, or an index that it cannot read.
        index = vault.sealed / "backup-index.json"
        for text, reason in ((None, "backup-index.json does not name it"), ("{}", "backup-index:members: ")):
            if text:
                index.write_text(text)
            for plan in (spend, refresh):
                run = plan()
                insist(run.returncode == 1 and reason in run.err and not run.folder.exists(), f"a plan beside an index without the file: {run.err}")
            insist(j.psbt_maps(files(sealed())[0]) == j.psbt_maps(j.with_hints(plain[2][0], theirs)), "Recovery stopped at the index")
        index.write_text(json.dumps({"files": {h.POLICY: ""}}))
        # An Escape pays no vault output. A Spend's change is its second output and a Refresh has one.
        marks = {"escape": (), "hot": (1,), "refresh": (0,)}
        for plan, texts, wanted in ((spend, plain[0], [(own, marks["escape"]), (own, marks["hot"])]), (refresh, plain[1], [(own, marks["refresh"])]),
                                    (sealed, plain[2], [(theirs, ())]), (named, plain[2], [(theirs, ())]), (recover, plain[2], [({}, ())])):
            for text, before, (hints, marked) in zip(files(plan()), texts, wanted, strict=True):
                insist(j.psbt_maps(text) == j.psbt_maps(j.with_hints(before, hints, *marked)), "a plan has other fields than OPR-94 names")
        run = spend()
        desk.takes(*desk.pair(vault, run, 20_000_000))

        # A file goes from holder to holder, and comes back with its fields as they were, altered or gone.
        packet = desk.cold(vault, named(), 2, 0)
        top, inputs, outputs = j.psbt_maps(packet.read_text())
        other = [{key: value[::-1] if key[:1] == b"\x06" else value for key, value in found.items()} for found in inputs]
        none = [{key: value for key, value in found.items() if key[:1] != b"\x06"} for found in inputs]
        for what, kept in (("its", inputs), ("altered", other), ("no", none)):
            packet.write_text(j.psbt_text(top, kept, outputs))
            run = desk.recover(vault, "finalize", "--psbt", packet)
            insist(run.returncode == 0 and "accepted by Bitcoin Core's mempool test" in run.out,
                   f"finalize refused a Recovery with {what} derivation fields: {run.err}")
        broken = [("carries a global extended public key", top | {b"\1" + bytes(78): bytes(4)}, inputs, outputs),
                  ("has a finalized input", top, [inputs[0] | {b"\x08": b"\0"}, *inputs[1:]], outputs)]
        point = c.public(vault.user)
        for key, value in ((b"\4" + point[1:] * 2, bytes(4)), (b"\2" + b"\xff" * 32, bytes(4)), (point, bytes(3)), (point, bytes(6))):
            broken += [("has a malformed derivation field", top, [inputs[0] | {b"\6" + key: value}, *inputs[1:]], outputs),
                       ("has a malformed derivation field", top, inputs, [outputs[0] | {b"\2" + key: value}])]
        for what, head, found, paid in broken:
            packet.write_text(j.psbt_text(head, found, paid))
            run = desk.recover(vault, "finalize", "--psbt", packet)
            insist(run.returncode == 1 and what in run.err and not run.folder.exists(), f"finalize took a file that {what}: {run.err}")

        # A file that fails refuses each plan that reads it, before any call, and takes no exit away.
        run = desk.plan(vault, "recover", "plan", "--wallet-policy", policy, "--to", core.address)
        insist(run.returncode == 2 and "\nUsage: " in run.err, f"--wallet-policy beside --sealed: {run.err}")
        policy.write_text(row["wallet_policy_json"] + "\n")
        for what, plan in (("spend", spend), ("refresh", refresh), ("sealed", sealed), ("named", named)):
            with Proxy(core, lambda *_: None) as proxy:
                run = plan(core=proxy)
            insist(run.returncode == 1 and "wallet-policy.json: wallet-policy:not-canonical" in run.err and not proxy.calls and not run.folder.exists(),
                   f"a plan from a damaged wallet policy: {what}: {proxy.calls} {run.err}")
        insist(files(recover()) == plain[2], "a Recovery without --wallet-policy changed with the file")
        policy.unlink()
        for plan in (spend, sealed):
            run = plan()
            insist(run.returncode == 1 and "wallet-policy.json: missing from the sealed set" in run.err, f"a plan without the file that the index names: {run.err}")
    finally:
        core("setmocktime", 0)


def recovered(desk):
    """A Recovery in the mempool has the vault's witness script and no authority to spend its change."""
    vault, coins = desk.vault(40_000_000, 30_000_000)
    lock = (vault.manifest["recovery_timelock"] & 0xFFFF) * 512
    try:
        desk.core("setmocktime", int(time.time()) + lock + 100_000)
        desk.core.mine(11)
        outputs = [(1_000_000, j.wpkh(vault.destinations[1])), (coins[0][2] - 1_010_000, vault.script)]
        desk.core("sendrawtransaction", finalize(vault, coins[:1], outputs, recovery=True))
        desk.refused(desk.spend(vault, 1_000_000), "unconfirmed vault authority not proved", "a Recovery as a parent", told=True)
    finally:
        desk.core("setmocktime", 0)


def receives(desk):
    """The one address is Bitcoin Core's own on every network, and a retired one is given no more."""
    core = desk.core
    vault, _ = desk.vault()
    descriptor, sealed = vault.manifest["vault_descriptor"], vault.sealed
    address, = core("deriveaddresses", descriptor)
    insist(core("getdescriptorinfo", descriptor)["descriptor"] == descriptor, "Bitcoin Core reads another descriptor")
    sets = Path(__file__).resolve().parents[1] / "reader_sets"
    for folder, wanted in (*((sets / name, known) for name, known in FROZEN.items()), (sealed, address)):
        run = desk.ask("receive", "--sealed", folder)
        insist((run.returncode, run.stdout, run.stderr) == (0, wanted + "\n", ""), f"the deposit address: {folder.name}: {run}")
    with open("/dev/full", "w") as full:
        for words in (("receive", "--sealed", sealed), ("receive", "--help"), ("status", "--sealed", sealed), ("backup", "verify", next_vault(desk))):
            run = desk.ask(*words, stdout=full)
            insist(run.returncode == 1 and "standard output could not be written" in run.stderr, f"a report that nobody saw: {run}")
    damaged = vault.folder / "damaged"
    shutil.copytree(sealed, damaged)
    (damaged / "wallet-id.txt").write_text("00" * 32 + "\n")
    run = desk.ask("receive", "--sealed", damaged)
    insist(run.returncode == 1 and "is refused: " in run.stderr and not run.stdout, f"a damaged set gave an address: {run}")
    shutil.copytree(sealed, sealed.with_name(f"{sealed.name}\ufffd"))  # What Lean makes of the last case's path.
    for words in ((), ("--sealed", sealed, "more"), ("--sealed", sealed, "--sealed", sealed),
                  ("--sealed", sealed, "--retire", "--retire"), ("--sealed", sealed, "--core", "127.0.0.1:1"),
                  ("--sealed", os.fsencode(sealed) + b"\xff")):
        run = desk.ask("receive", *words)
        insist(run.returncode == 2 and "Usage: " in run.stderr and not run.stdout, f"the grammar of receive: {words}: {run}")
    for value in ("more", ""):
        run = desk.ask("--sealed", sealed, "receive", "--retire", value)
        insist(run.returncode == 2 and not run.stdout and not list(sealed.parent.glob("*.retired")), f"the grammar of receive: {run}")
    for command, text in (("receive", "every deposit reuses this address"), ("balance", "never available-to-spend"),
                          ("balance", "keeps counting until that spend confirms"),
                          *((name, "First cut the power of the coordinator.\nDo nothing while you may still be captive.")
                            for name in ("freeze", "rotate", "retire", "escape-wallet", "recover"))):
        insist(text in desk.ask(command, "--help").stdout, f"the help of {command} lacks: {text}")

    # The mark lies beside the folder, by whatever name the folder is given, and the sealed set stays as it was.
    held = lambda: {path: path.is_file() and path.read_bytes() for path in sealed.rglob("*")}
    before = held()
    run = desk.ask("receive", "--sealed", f"{sealed}/", "--retire")
    wallet = (sealed / "wallet-id.txt").read_text().strip()
    mark = sealed.with_name(f"{sealed.name}.{wallet[:16]}.retired")
    row = json.loads(mark.read_text()) if mark.exists() else {}
    insist(run.returncode == 0 and run.stdout.startswith(f"retired {address}\n") and (row.get("wallet_id"), row.get("address")) ==
           (wallet, address) and before == held(), f"retiring an address: {run} {row}")
    link = vault.folder / "link"
    link.symlink_to(sealed)
    for words in ((sealed,), (link,), (sealed, "--retire")):
        run = desk.ask("receive", "--sealed", *words)
        insist(run.returncode == 1 and "is retired" in run.stderr and not run.stdout and address not in run.stderr,
               f"a retired address was given: {run}")


def balances(desk):
    """Every confirmed coin with its height and remaining time, whatever the mempool does, and an empty vault."""
    core, lock = desk.core, 4194304 + 1  # 512 s
    vault, _ = desk.vault(recovery_lock=lock)
    backup = vault.folder / "backup.json"
    shutil.copyfile(vault.sealed / "descriptor-backup.json", backup)
    flags, nagged = ("--core-auth", desk.auth, "--core"), []

    def shows(coins, what):
        """The report as computed here from Bitcoin Core's own headers."""
        tip = core("getblockheader", core("getbestblockhash"))
        clock, due, lines = tip["mediantime"], [], []
        for txid, vout, amount in sorted(coins):
            tx = core("getrawtransaction", txid, True)
            height = core("getblockheader", tx["blockhash"])["height"]
            due.append(core("getblockheader", core("getblockhash", height - 1))["mediantime"] + 512)
            left = f"{due[-1] - clock} s after the tip's {clock}" if due[-1] > clock else f"0 s left, reached at the tip's {clock}"
            young = "coinbase" in tx["vin"][0] and tip["height"] < height + 99
            lines.append(f"coin {txid}:{vout} {amount} sat: spendable at median time past {due[-1]}, {left}; confirmed at height {height}" +
                         (f"; a coinbase output, not before height {height + 99}" if young else ""))
        wanted = "\n".join([f"tip height {tip['height']}, median time past {clock}", *lines,
                            f"earliest maturity at median time past {min(due)}" if due else "the vault holds no confirmed coin",
                            f"confirmed-chain total, not available-to-spend value: {len(coins)} coin(s), {sum(coin[2] for coin in coins)} sat\n"])
        for source in (("--sealed", vault.sealed), ("--backup", backup)):
            with Proxy(core, lambda *_: None) as proxy:
                run = desk.ask("balance", *source, *flags, f"{j.HOST}:{proxy.server_port}")
            insist(run.returncode == 0 and run.stdout == wanted, f"a balance: {what}: {run.stdout}{run.stderr} and not {wanted}")
            past = 512 - max(0, min(due) - clock) if due else 0
            share = "5/6" if 6 * past >= 5 * 512 else "2/3" if 3 * past >= 2 * 512 else None
            insist(re.findall("WARNING: a coin is past (.*) of the vault's timelock", run.stderr) == ([share] if share else []),
                   f"the warning at {past} s of a lock of 512 s: {run.stderr}")
            nagged.append(share)
            called = {name for name, _ in proxy.calls}
            insist(called <= METHODS - {"gettxout", "gettxspendingprevout", "getmempoolinfo", "estimatesmartfee"},
                   f"a balance made another call: {called}")

    try:
        shows([], "an empty vault")
        # The block of `edge` moves the median time past by 1000 s, so its own time and its predecessor's differ.
        old = desk.pay(vault, 1_000_000)
        born = core("getblockheader", core("getblockhash", core("getblockcount") - 1))["mediantime"]
        # Just before each of the two marks of a lock of 512 s, and just after it.
        for age in (341, 342, 426, 427, 700):
            desk.later(born + age - core("getblockheader", core("getbestblockhash"))["mediantime"])
            shows(old, f"a coin of {age} s")
        insist(nagged[2:] == [mark for mark in (None, "2/3", "2/3", "5/6", "5/6") for _ in range(2)], f"the marks of OPR-63: {nagged}")
        core("setmocktime", core("getblockheader", core("getbestblockhash"))["mediantime"] + 1000)
        core.mine(5)
        edge = desk.pay(vault, 500_000, 40_000)
        coins = old + edge + desk.pay(vault, 30_000)
        block, = core("generatetoaddress", 1, core("deriveaddresses", vault.manifest["vault_descriptor"])[0])
        reward = core("getblock", block, 2)["tx"][0]
        coins.append((reward["txid"], 0, int(reward["vout"][0]["value"] * j.COIN)))
        shows(coins, "coins of four ages")
        spend = core("sendrawtransaction", finalize(vault, edge[:1], [(100_000, vault.script), (380_000, j.wpkh(vault.destinations[0]))]))
        shows(coins, "a coin spent in the mempool")
        core.mine()
        shows([coin for coin in coins if coin != edge[0]] + [(spend, 0, 100_000)], "a confirmed spend with its change")
    finally:
        core("setmocktime", 0)

    here = f"{j.HOST}:{core.rpc}"
    for words in ((), ("--sealed", vault.sealed, "--backup", backup, *flags, here), ("--sealed", vault.sealed, *flags, "nowhere"),
                  ("--sealed", vault.sealed, "--core", here), ("--sealed", vault.sealed, "--out", backup, *flags, here)):
        run = desk.ask("balance", *words)
        insist(run.returncode == 2 and "Usage: " in run.stderr and not run.stdout, f"the grammar of balance: {words}: {run}")
    backup.write_text(backup.read_text().replace('"regtest"', '"signet"'))
    with Proxy(core, lambda *_: None) as proxy:
        run = desk.ask("balance", "--backup", backup, *flags, f"{j.HOST}:{proxy.server_port}")
    insist(run.returncode == 1 and "does not serve the network" in run.stderr and not run.stdout and
           [name for name, _ in proxy.calls] == ["getblockchaininfo"], f"a balance on another network: {proxy.calls} {run}")


class Latest(dict):
    """The runs by their primary as it was signed. The program sends it without its full parents."""

    def __missing__(self, _):
        return list(self.values())[-1]


class Rotation:
    """The steps of `rotate` for one vault, with a file of the watch beside its record of requests."""

    def __init__(self, desk, stack, *amounts):
        self.desk, self.core = desk, desk.core
        self.vault, self.coins = desk.vault(*amounts)
        self.folder, self.sealed = self.vault.folder, self.vault.sealed
        self.record, self.journal = self.folder / "rotation", self.folder / "journal"
        self.hash = self.vault.manifest["manifest_hash"]
        self.kept = self.folder / f"journal.{self.hash[:16]}.watch"
        for path in (self.journal, self.kept):
            c.write_private(path, "")
        c.write_private(self.folder / "coordinator.key", self.vault.coordinator.hex() + "\n")
        self.stand = SimpleNamespace(folder=self.folder, operator=desk.operator, vault=self.vault, runs=Latest(), auth=desk.auth,
                                     key=self.folder / "coordinator.key", ports=range(19000, 19005))
        s.Desk.serving(self.stand, stack, self.stand.ports)

    def step(self, name, *words, core=None, sealed=None, **options):
        return self.desk.ask("rotate", name, "--sealed", sealed or self.sealed, "--record", self.record, "--core",
                             f"{j.HOST}:{core.server_port if core else self.core.rpc}", "--core-auth", self.desk.auth, *words, **options)

    def complete(self, *words, **options):
        return self.step("complete", "--journal", self.journal, *words, **options)

    def steps(self):
        return [json.loads(line) for line in self.record.read_text().splitlines()]

    def plan(self, trigger="duress", *words):
        """The signed pair of a planned sweep."""
        self.out = self.folder / f"sweep-{len(self.stand.runs)}"
        run = self.step("plan", "--trigger", trigger, "--sweep", self.out, *words)
        insist(run.returncode == 0, f"a plan of a rotation was refused: {run}")
        _, self.pair = self.desk.signed(self.vault, self.out / "request.json", self.out / "hot.psbt", self.out / "escape.psbt")
        self.desk.takes(*self.pair)
        return run

    def sweep(self, *sent, journal=None):
        """`rotate sweep` of the planned pair. `sent` is what reaches the network at the first request."""
        primary = (self.out / "hot.psbt").read_text().strip()
        run = s.Run(self.stand, f"run-{len(self.stand.runs)}", primary, [s.NULL])
        run.journal, run.recorded = journal or self.journal, []

        def post():
            run.recorded.append(self.steps()[-1])
            for packet in sent:
                self.core("sendrawtransaction", packet)

        run.on_post = post
        run.start("rotate", "sweep", "--record", self.record, "--hot", self.out / "hot.psbt", "--escape", self.out / "escape.psbt",
                  "--valid-secs", s.TTL, "--watch-grace-secs", s.GRACE, core=f"{j.HOST}:{self.core.rpc}")
        return run.end(b"SPEND\n" + self.vault.pins[1] + b"\n")

    def refused(self, run, reason, what, later=False):
        """Refused with nothing deleted, and a later run is asked for only where it can end otherwise."""
        insist(run.returncode == 1 and reason in run.stderr and self.kept.exists() and not run.stdout, f"{what}: {run}")
        insist(("run this again later" in run.stderr) is later, f"the advice after {what}: {run.stderr}")

    def says(self, run, code, reason, what):
        """Recorded, with the file of the watch deleted. An inconclusive end tells its whole report on standard error.
        The file is put back for the next case."""
        insist(run.returncode == code and reason in (run.stderr if code else run.stdout) and
               ("What is yours to do:" in run.stderr and not run.stdout) is bool(code), f"{what}: {run}")
        insist(not self.kept.exists(), f"the watch's file is still there: {what}")
        c.write_private(self.kept, "")
        return self.steps()[-1]

    def unseen(self, record):
        """This record as if no step had seen a coin on the confirmed chain."""
        rows = [json.loads(line) for line in record.splitlines()]
        self.record.write_text("".join(json.dumps(row | {"coins": {}} if row["step"] != "sweep" else row | {"vault": {}}) + "\n" for row in rows))


def claimed(move, record, escape):
    """This record as if an earlier run had seen this Escape confirmed."""
    move.record.write_text(record + json.dumps({"step": "complete", "manifest_hash": move.hash, "escape_txid": escape.txid}) + "\n")


def unread(*txids):
    """A Bitcoin Core that has deleted the blocks with these transactions."""
    return lambda method, params, *_: method == "getrawtransaction" and params[0] in txids and (
        b'[{"jsonrpc":"2.0","id":0,"error":{"code":-1,"message":"Block not available (pruned data)"}}]')


def point(coin):
    return f"{coin[0]}:{coin[1]}"


def next_vault(desk, **changed):
    """A sealed set of keys that no vault of this test has, as the ceremony makes it."""
    desk.named += 1
    root = desk.root / f"next-{desk.named}"
    root.mkdir()
    made = h.Desk(root, desk.operator, desk.verifier, next(row for row in h.VAULTS if row["threshold"] == 3) | {"network": "regtest"})
    return made.make(made.spec(option=False) | changed)[0] / "sealed"


def rotates(desk):
    """A sweep is recorded before it is sent, and only the confirmed chain ends the rotation."""
    core = desk.core
    with ExitStack() as stack:
        move = Rotation(desk, stack, 30_000_000, 20_000_000)
        run = move.plan()
        (first,) = move.steps()
        insist("First the sweep, then the next vault." in run.stdout and "No route moves the whole vault and leaves it in use." in run.stdout
               and "It names every coin that is confirmed" in run.stdout and "50000000 sat in 2 coin(s)" in run.stdout, f"the plan: {run.stdout}")
        insist(move.record.stat().st_mode & 0o077 == 0 and (first["step"], first["trigger"], first["sweep_first"], first["successor"]) ==
               ("plan", "duress", True, None) and first["predecessor"]["manifest_hash"] == move.hash and
               first["coins"] == {point(coin): coin[2] for coin in move.coins}, f"the first line of the record: {first}")
        move.refused(move.complete(), "the record has no sweep of this vault", "an end without a sweep")
        (late,) = desk.pay(move.vault, 1_000_000)
        same = move.sweep(journal=move.record)
        insist(same.status == 1 and "name the same file" in same.err and not same.posts, f"one file for both records: {same}")
        hot, escape = move.pair
        sweep = move.sweep(escape.final())
        insist(sweep.status == 0 and "pays" in sweep.out and "to the sealed escape wallet" in sweep.out, f"a sweep was not observed: {sweep}")
        told = sweep.out.find("THIS SWEEP ENDS THE VAULT")
        insist(-1 < told < sweep.out.find(f"\n  {point(late)} 1000000 sat") < sweep.out.find("authorization"), f"what the sweep leaves: {sweep.out}")
        row = sweep.recorded[0]
        insist(row["step"] == "sweep" and (row["payment_txid"], row["escape_txid"]) == (hot.txid, escape.txid) and
               row["coins"] == first["coins"] and point(late) in row["vault"], f"the record at the first request: {row}")
        move.refused(move.complete(), "2 coin(s) of the last sweep are not spent on the confirmed chain", "an Escape in the mempool", later=True)

        core.mine()
        before, watching = move.record.read_text(), Path(f"{move.kept}.lock")
        move.refused(move.step("complete"), "name that record with --journal", "an end without the record of requests")
        move.refused(move.step("complete", "--journal", move.folder / "none"), "none", "a record of requests that is not there")
        with watching.open("a") as lock:
            watching.chmod(0o600)
            fcntl.flock(lock, fcntl.LOCK_EX)
            move.refused(move.complete(), "another watch holds", "a watch that still runs")
        # The report meets a full pipe, so the command waits after its last line in the record.
        read, write = os.pipe()
        os.write(write, bytes(fcntl.fcntl(write, fcntl.F_SETPIPE_SZ, 4096)))
        with ThreadPoolExecutor(1) as pool, watching.open("a") as lock:
            done = pool.submit(move.complete, stdout=write)
            j.until(lambda: move.steps()[-1]["step"] == "complete" or done.done(), 60, "the end of the rotation")
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                free = True
            except BlockingIOError:
                free = False
            os.close(write)
            with open(read, "rb") as pipe:
                pipe.read(4096)
                text = pipe.read().decode()
            run = done.result()
        insist(not free, "a watch could start before the rotation was told complete")
        run.stdout = text
        row = move.says(run, 0, f"Its Escape {escape.txid} is confirmed", "an Escape in a block")
        insist("THE ROTATION IS NOT COMPLETE before the next vault exists" in text and "only Recovery moves them" in text, f"the report: {text}")
        insist(row["escape_txid"] == escape.txid and sorted(row["swept"]) == sorted(first["coins"]) and row["left"] == {point(late): late[2]}
               and len(row["burned"]) == 15 and row["watch_file_deleted"] is True and row["successor"] is None
               and set(row["wallets"]) == {"Hot wallet 0", "escape wallet"}, f"the last line of the record: {row}")
        run = move.complete("--successor", next_vault(desk))
        insist("The rotation is in the record." in run.stdout and "NOT COMPLETE" not in run.stdout, f"a rotation with its next vault: {run}")
        insist(move.says(run, 0, "none of its 15 keys", "a next vault")["successor"], "the next vault is not in the record")
        # The watch was given the record of requests by its own name, so its file lies beside that one.
        link = move.folder / "link"
        link.symlink_to(move.journal)
        run = move.step("complete", "--journal", link)
        insist(run.returncode == 0 and "NO FILE OF A WATCH WAS BESIDE --journal" in run.stdout and "Deleted what" not in run.stdout and
               move.kept.exists() and move.steps()[-1]["watch_file_deleted"] is False, f"no file of a watch: {run}")

        # The escape wallet spends its coin on, so only the blocks show the Escape.
        k.escape_keys(core, "escape", move.vault.destinations[0])
        core("rescanblockchain", wallet="escape")
        core("sendall", [core.address], wallet="escape")
        core.mine(2)
        # The sweep is recorded 20 hours later than the median time past of the blocks, as if those had been slow.
        rows = [json.loads(line) for line in before.splitlines()]
        move.record.write_text("".join(json.dumps(row | {"time": row["time"] + 20 * 3600}) + "\n" for row in rows))
        with Proxy(core, lambda *_: None) as proxy:
            row = move.says(move.complete(core=proxy), 0, f"Its Escape {escape.txid} is confirmed", "an Escape that was spent on")
        last = max(index for index, (name, _) in enumerate(proxy.calls) if name == "gettxout")
        rest = proxy.calls[last + 1:]
        insist(row["escape_txid"] == escape.txid and {name for name, _ in rest} == {"getblockheader", "getrawtransaction"} and
               all(len(params) == 3 and params[1] is False for name, params in rest if name == "getrawtransaction"),
               f"the calls that read the blocks: {rest}")
        with Proxy(core, unread(hot.txid, escape.txid)) as proxy:
            claimed(move, before, escape)
            row = move.says(move.complete(core=proxy), 0, f"An earlier run saw its Escape {escape.txid} confirmed", "an Escape that an earlier run saw")
            insist(row["escape_txid"] == escape.txid, f"an Escape that an earlier run saw is not in the record: {row}")
            move.record.write_text(before)
            row = move.says(move.complete(core=proxy), 1, f"WHETHER THE CHAIN HAS THE ESCAPE {escape.txid} IS UNKNOWN", "blocks that are gone")
            insist(row["escape_txid"] is None, f"an Escape that nobody saw is in the record: {row}")
            move.unseen(before)
            move.refused(move.complete(core=proxy), "A Bitcoin Core that still has the blocks", "coins that were never seen and blocks that are gone")
        move.unseen(before)
        move.says(move.complete(), 0, "is confirmed", "coins that were never seen and an Escape in a block")

        # The same sweep, sent by another command: only the record of requests has it.
        move.record.write_text(before.splitlines(True)[0])
        (request,) = [json.loads(line) for line in move.journal.read_text().splitlines()]
        move.says(move.complete("--request", request["commitment_id"]), 0, f"Its Escape {escape.txid} is confirmed", "a sweep by its id")
        move.refused(move.complete("--request", "00" * 32), "has no Spend of this vault with the id", "an unknown id")
        run = move.step("complete", "--request", request["commitment_id"])
        insist(run.returncode == 2 and "--request needs --journal" in run.stderr, f"an id without the record of requests: {run}")


def rotates_not(desk):
    """The first PIN, a coin that something else took and a rotation without a sweep."""
    core = desk.core
    with ExitStack() as stack:
        move = Rotation(desk, stack, 30_000_000, 20_000_000)
        move.plan("compromise")
        hot, escape = move.pair
        sweep = move.sweep(hot.final())
        insist(sweep.status == 1 and "inconclusive" in sweep.err and "rotate complete finds out" in sweep.err, f"a sweep that did not go out: {sweep}")
        core.mine()
        opened = "the chain has the payment of the pair, so nothing was swept. THE VAULT CAN STILL BE OPEN"
        record = move.record.read_text()
        move.refused(move.complete(), opened, "the payment of the pair")
        # The payment can be the one of another pair over the same coins.
        *rows, sent = [json.loads(line) for line in record.splitlines()]
        other = [sent | {"payment_txid": "11" * 32}, sent | {"escape_txid": "00" * 32}]
        for text in (record, "".join(json.dumps(row) + "\n" for row in rows + other)):
            claimed(move, text, escape)
            with Proxy(core, unread(escape.txid)) as proxy:
                move.refused(move.complete(core=proxy), opened, "the payment of the pair after a reorganisation")
        move.record.write_text(record)
        amount, script = hot.outputs[1]
        core("sendrawtransaction", finalize(move.vault, [(hot.txid, 1, amount)], [(amount - 10_000, bytes.fromhex(core("getaddressinfo", core.address, wallet="miner")["scriptPubKey"]))]))
        core.mine()
        move.refused(move.complete(), opened, "the payment of the pair with its change spent")

    with ExitStack() as stack:
        move = Rotation(desk, stack, 30_000_000)
        # The line of the record is shorter than this, and each file of the sweep is longer.
        run = move.step("plan", "--trigger", "duress", "--sweep", move.folder / "cut", largest=1200)
        insist(run.returncode == 1 and "The plan is in" in run.stderr and "Use nothing that is in the folder" in run.stderr and
               not (move.folder / "cut").exists() and len(move.steps()) == 1, f"a sweep that could not be written: {run}")
        move.plan()
        hot, escape = move.pair
        move.sweep()
        core("sendrawtransaction", finalize(move.vault, move.coins, [(29_000_000, move.vault.script), (900_000, hot.outputs[0][1])]))
        core.mine()
        record = move.record.read_text()
        claimed(move, record, escape)
        row = move.says(move.complete(), 1, f"THE CHAIN DOES NOT SHOW THE ESCAPE {escape.txid}", "a coin that something else took")
        insist(row["escape_txid"] is None, f"an Escape that nobody saw is in the record: {row}")
        move.unseen(record)
        run = move.complete()
        move.refused(run, "no block since the sweep has the Escape", "a coin that was never seen", later=True)
        insist("begin again with rotate plan" in run.stderr, f"the way out for a coin that never confirms: {run.stderr}")

        # After any other trigger the next vault comes first, and nothing is deleted.
        next_ = next_vault(desk)
        other = move.folder / "other"
        for name, words, code, reason in (
                ("no-trigger", ("--trigger", "theft"), 2, "--trigger is one of duress, compromise"),
                ("no-next", ("--trigger", "patch"), 1, "the trigger is compromise"),
                ("no-history-next", ("--trigger", "full-history"), 1, "the trigger is compromise"),
                ("x.watch", ("--trigger", "duress"), 1, "has the name of a file of the watch"),
                ("other", ("--trigger", "duress"), 1, "has no step of a rotation"),
                ("out/deep/record", ("--trigger", "duress", "--sweep", move.folder / "out"), 1, "lies inside it"),
                ("out/record", ("--trigger", "duress", "--sweep", f"{move.folder}/out/"), 1, "lies inside it")):
            move.record = move.folder / name
            c.write_private(other, "notes\n")
            run = move.step("plan", *words)
            insist(run.returncode == code and reason in run.stderr and other.read_text() == "notes\n" and
                   not (move.folder / "out").exists() and (name == "other" or not move.record.exists()), f"a plan of a rotation: {name}: {run}")
            other.unlink()
        move.record = move.folder / "full-history"
        run = move.step("plan", "--trigger", "full-history", "--successor", next_)
        insist(run.returncode == 0 and "The next vault is there. The coins can move now." in run.stdout and
               move.steps()[-1]["sweep_first"] is False, f"a rotation for a nearly full history: {run}")
        move.record = move.folder / "patch"
        run = move.step("plan", "--trigger", "patch", "--successor", next_)
        insist(run.returncode == 0 and "The next vault is there. The coins can move now." in run.stdout, f"a rotation for a patch: {run}")
        move.refused(move.complete(), "the vault still holds 1 coin(s)", "a vault that still holds a coin", later=True)
        change = min(move.steps()[-1]["coins"]).split(":")
        core("sendrawtransaction", finalize(move.vault, [(change[0], int(change[1]), 29_000_000)], [(28_000_000, hot.outputs[0][1])]))
        core.mine()
        run = move.complete()
        insist(run.returncode == 0 and "the vault holds no coin on the confirmed chain" in run.stdout and "The rotation is in the record." in
               run.stdout and move.kept.exists() and move.steps()[-1]["watch_file_deleted"] is False, f"the end after a patch: {run}")

        # `POL-17`: no Hot spend, so no sweep.
        move.sealed = next_vault(desk, hot_allowlist=[])
        manifest = json.loads((move.sealed / "manifest.json").read_text())
        desk.pay(SimpleNamespace(script=j.vault_script(SimpleNamespace(manifest=manifest))), 3_000_000)
        move.record = move.folder / "bare"
        run = move.step("plan", "--trigger", "duress")
        insist(run.returncode == 0 and "NO SWEEP CAN BE COMPOSED NOW: the Hot allowlist is empty" in run.stdout and "\n1. Recovery: " in run.stdout
               and "The Escape: every coin" not in run.stdout and "3000000 sat in 1 coin(s)" in run.stdout and len(move.steps()) == 1,
               f"a vault without a Hot wallet: {run}")
        run = move.step("plan", "--trigger", "duress", "--sweep", move.folder / "out")
        insist(run.returncode == 1 and "no sweep can be composed: nothing was written" in run.stderr and not (move.folder / "out").exists()
               and len(move.steps()) == 1, f"a sweep of a vault without a Hot wallet: {run}")

        # The payment goes to the first Hot wallet with the shortest script. The longer one has the smaller dust limit.
        wallet = lambda form, name: c.checksum(f"{form}({h.Account(h.seed(name), "84'/1'/0'", 'regtest').text()}/*)" + ")" * form.count("("))
        hot = [wallet("wsh(pk", "Hot 0"), wallet("pkh", "Hot 1"), wallet("pkh", "Hot 2")]
        move.sealed = next_vault(desk, hot_allowlist=hot)
        manifest = json.loads((move.sealed / "manifest.json").read_text())
        desk.pay(SimpleNamespace(script=j.vault_script(SimpleNamespace(manifest=manifest))), 3_000_000)
        move.record = move.folder / "three"
        run = move.step("plan", "--trigger", "duress", "--sweep", move.folder / "three-sweep")
        insist(run.returncode == 0, f"a sweep of a vault with three Hot wallets: {run}")
        paid = core("decodepsbt", (move.folder / "three-sweep/hot.psbt").read_text().strip())["tx"]["vout"][0]
        wanted = core("deriveaddresses", manifest["hot_allowlist"][0], [0, 0])
        insist((int(paid["value"] * 100_000_000), [paid["scriptPubKey"]["address"]]) == (546, wanted), f"the smallest payment: {paid}, {wanted}")


CASES = (rotates, rotates_not, recovers_some, set_aside, recovers_long, recovers, devices, confirms, unsupported, altered, parents, replies, coverage, early,
         refreshes, recovered, balances, receives)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bindir", type=Path)
    parser.add_argument("--only", choices=[case.__name__ for case in CASES])
    args = parser.parse_args()
    script = Path(__file__).resolve()
    alone = ["sh", script.with_name("live-ram.sh"), "--net", sys.executable, "-I", script, args.bindir.resolve(), "--only"]
    if not args.only:
        # Every case has its own Bitcoin Core and its own network, the longest first.
        with ThreadPoolExecutor(4) as pool:
            runs = list(pool.map(lambda case: subprocess.run([*alone, case.__name__]).returncode, CASES))
        sys.exit(any(runs))
    if os.getpid() != 1:
        os.execvp("sh", [*alone, args.only])
    subprocess.run([shutil.which("ip"), "link", "set", "lo", "up"], check=True)
    os.umask(0o077)
    inventory = []
    try:
        with c.ram_folder("policy-plan-") as root, ExitStack() as stack:
            core = stack.enter_context(j.Core(root, inventory).running())
            (case,) = (case for case in CASES if case.__name__ == args.only)
            began = time.monotonic()
            case(Desk(root, args.bindir, core, inventory))
            j.log(f"{args.only}: {case.__doc__.splitlines()[0]} ({time.monotonic() - began:.1f} s)")
        print("plan: PASS")
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"plan: {error}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
