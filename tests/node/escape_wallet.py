"""`btc-policy-operator escape-wallet serve` for a 2-of-3 multisig escape wallet, against a scripted
Bitcoin Core, and for one package against a real one.

A child pays for its own signed size (`OPR-86`). One that would pay more than `--max-child-fee` at the
package feerate is refused before any submission, and before the wallet is asked for a signature when no
child could be small enough. The package feerate is the backend's mempool or relay minimum when that is higher.
The shared credential and a request that is being read are in locked memory only, which no dump holds.
A real Bitcoin Core with a dear minimum takes the package. A package is submitted
with `maxfeerate` 0 and with at most 404 000 weight units, and keeps its child until that pays too little.
The child spends every output that pays the escape wallet, whichever the export names, and pays the first one's
script, never an address of the Bitcoin Core wallet. It makes good a fee that
the export overstates, once Bitcoin Core has told the true one, and pays for its relay only where it replaces a
child that is still in the mempool.
With `--connections`, the program ends only once every proved export has its answer and its record.
On a routable endpoint only a caller whose certificate is bound to a member's sealed channel key
is served: no certificate, an unbound one, one bound to a key the manifest does not seal and the
coordinator's own binding are each refused before a request is read. The member-bound session
itself runs in the operator drill, where the guardians' nodes export to the wallet."""

import base64
from contextlib import contextmanager
from concurrent.futures import ThreadPoolExecutor
import http.server
import json
import os
from pathlib import Path
import resource
import select
import shutil
import signal
import socket
import ssl
import subprocess
import sys
import threading
import time
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import escape_operator
import heap
import journey as j
import kit as k
import lifecycle as l
import tls as t
from ceremony import insist

RATE = 20
PARENT_VSIZE = 150
AMOUNT = 100_000
COIN = 100_000_000
# Two signatures and the script of three keys.
WITNESS = b"\x04\x00" + 2 * (b"\x48" + bytes(72)) + b"\x69" + bytes(105)
# The child the scripted Core signs for one exported output: 94 bytes, its marker and flag, and its witness.
CHILD_WEIGHT = 4 * 94 + 2 + len(WITNESS)
CHILD_VSIZE = CHILD_WEIGHT // 4
# With the parent at RATE: the fee of that child, and what a child pays at the least, whatever its witness.
CHILD_FEE, LEAST_FEE = RATE * (PARENT_VSIZE + CHILD_VSIZE), RATE * (PARENT_VSIZE + 94)
# One sat/kvB above RATE is RATE + 1 in whole sat/vB.
RISEN, RISEN_FEE = RATE * 1000 + 1, (RATE + 1) * (PARENT_VSIZE + CHILD_VSIZE)


class Core(http.server.ThreadingHTTPServer):
    """Answers the wallet's startup check, decodes one parent, and signs and takes its child when
    `signs` is set. Every method asked is kept, and every package submitted."""

    signs = False

    def __init__(self, txid, script=""):
        super().__init__((l.HOST, 0), CoreHandler)
        self.txid = txid
        self.script = script
        self.floor = self.least = 1000
        self.weight = 4 * PARENT_VSIZE
        # What each output of the parent holds, what the parent pays, sat/kvB of relay, and the children in the mempool.
        self.outputs = [AMOUNT]
        self.fees = [0]
        self.relay = 1000
        self.resident = set()
        self.methods = []
        self.packages = []
        # The bytes that each next signature is longer.
        self.longer = []
        self.decodes = threading.Event()
        self.decodes.set()


class CoreHandler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *_):
        pass

    def do_POST(self):
        rows = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        replies = []
        for row in rows if isinstance(rows, list) else [rows]:
            method = row["method"]
            self.server.methods.append(method)
            if method == "getwalletinfo":
                result = '{"walletname":"escape"}'
            elif method == "decoderawtransaction":
                self.server.decodes.wait(30)
                result = (f'{{"txid":"{self.server.txid}","vsize":{PARENT_VSIZE},"weight":{self.server.weight},'
                          '"vout":[' + ",".join(f'{{"value":{amount / COIN:.8f},"n":{n},"scriptPubKey":{{"hex":"{self.server.script}"}}}}'
                                                for n, amount in enumerate(self.server.outputs)) + "]}")
            elif method == "getmempoolinfo":
                result = (f'{{"mempoolminfee":{self.server.floor / COIN:.8f},"minrelaytxfee":{self.server.least / COIN:.8f},'
                          f'"incrementalrelayfee":{self.server.relay / COIN:.8f}}}')
            elif method == "getmempoolentry":
                result = "{}" if row["params"][0] in self.server.resident else None
            elif self.server.signs:
                result = json.dumps(self.signer(method, row["params"])).replace('"@', "").replace('@"', "")
            else:
                result = None
            missing = -5 if method == "getmempoolentry" else -32601
            fields = f'"result":{result}' if result else f'"error":{{"code":{missing}}}'
            replies.append(f'{{"jsonrpc":"2.0","id":{json.dumps(row["id"])},{fields}}}')
        data = (f"[{','.join(replies)}]" if isinstance(rows, list) else replies[0]).encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(data)


    def signer(self, method, params):
        """The escape keys' side: the child, signed, then taken."""
        if method == "signrawtransactionwithwallet":
            raw, longer = bytes.fromhex(params[0]), self.server.longer.pop(0) if self.server.longer else 0
            witness = WITNESS * (raw[4] - 1) + WITNESS[:-106] + bytes([105 + longer]) + bytes(105 + longer)
            return {"complete": True, "hex": (raw[:4] + b"\x00\x01" + raw[4:-4] + witness + raw[-4:]).hex()}
        insist(method == "submitpackage", f"the wallet called {method}")
        self.server.packages.append(params)
        signed = bytes.fromhex(params[0][1])
        txid = l.hash256(signed[:4] + signed[6:51 + 41 * signed[6]] + signed[-4:])[::-1].hex()
        self.server.resident = {txid}
        base = self.server.fees.pop(0) if len(self.server.fees) > 1 else self.server.fees[0]
        return {"package_msg": "success", "tx-results": {name: {"txid": name, "fees": {"base": f"@{base / COIN:.8f}@"}}
                                                         for name in (self.server.txid, txid)}}


def launch(operator, root, sealed, core, ceiling, *extra):
    return l.Node([operator, "escape-wallet", "serve", "--sealed", sealed, "--credential", root / "credential.hex",
                    "--core", f"{l.HOST}:{core.server_port}", "--core-auth", root / "core.auth", "--wallet", "escape",
                    "--package-feerate", str(RATE), "--max-child-fee", str(ceiling), *extra], root)


def serve(*arguments):
    child = launch(*arguments)
    insist(json.loads(child.line())["event"] == "serving", "escape-wallet serve did not start")
    return child


def scripted(txid, vault):
    keys = sorted(row.points[1] for row in vault.destinations[:3])
    return Core(txid, "0020" + c.sha256(b"\x52" + b"".join(b"\x21" + key for key in keys) + b"\x53\xae").hex())


@contextmanager
def answering(core):
    with core:
        core.signs = True
        worker = threading.Thread(target=core.serve_forever)
        worker.start()
        try:
            yield core
        finally:
            core.shutdown()
            worker.join(timeout=5)


def paid(core):
    """What each submitted child pays, which spends all that the parent pays the escape wallet: its one amount
    stands after its inputs, before its script, witness and lock time."""
    children = [bytes.fromhex(package[1]) for package, *_ in core.packages]
    scripts = {child[17 + 41 * child[6]:][:child[16 + 41 * child[6]]].hex() for child in children}
    insist(scripts <= {core.script}, f"a child pays another script than the parent's output to the escape wallet: {scripts}")
    return [sum(core.outputs[:child[6]]) - int.from_bytes(child[8 + 41 * child[6]:][:8], "little") for child in children]


def child_fee_ceiling(operator, root, vault, credential, port):
    """An export whose child needs one sat more than the ceiling is not submitted, and the wallet is not asked
    for anything where no child could need less. At the ceiling itself the package goes out. The fee follows the
    higher one of the backend's mempool minimum and its relay minimum, once that is above the flag. A caller that connected first and says nothing holds
    up neither."""
    txid = os.urandom(32).hex()
    with answering(scripted(txid, vault)) as core:
        for core.floor, core.least, needed, ceiling in (
                (1000, 1000, LEAST_FEE, LEAST_FEE - 1), (1000, 1000, CHILD_FEE, CHILD_FEE - 1),
                (RATE * 1000, 1000, CHILD_FEE, CHILD_FEE), (RISEN, 1000, RISEN_FEE, RISEN_FEE - 1),
                (1000, RISEN, RISEN_FEE, RISEN_FEE)):
            del core.methods[:], core.packages[:]
            wallet = serve(operator, root, vault.sealed, core, ceiling)
            try:
                with socket.create_connection((l.HOST, port), timeout=30) as silent, \
                        socket.create_connection((l.HOST, port), timeout=30) as link:
                    proved = session(link, vault, txid)
                    # The wallet hangs up on the silent caller after five seconds, so it is still served.
                    insist(not select.select([silent], [], [], 0)[0], "a silent caller held up a guardian's session")
                    status = export(link, credential, *proved)
                events = [json.loads(wallet.line()) for _ in range(2)]
                event = next(row for row in events if row.get("reason", "export ").startswith("export "))
            finally:
                wallet.kill()
            wanted = (200, [needed]) if ceiling == needed else (503, [])
            above = f"needs a child fee above --max-child-fee {ceiling}"
            insist((status, paid(core)) == wanted and (status == 200 or above in event["reason"]),
                   f"ceiling {ceiling}: HTTP {status}, children paid {paid(core)}: {event}")
            asked = set(core.methods) - {"getwalletinfo", "decoderawtransaction", "getmempoolinfo"}
            insist(needed > LEAST_FEE or not asked, f"the wallet called {sorted(asked)} for a child above its ceiling")


def packages(operator, root, vault, credential, port):
    """One parent exported again and again, to one serving wallet."""
    limit = 404_000 - CHILD_WEIGHT
    # At this floor the second signature is 3 bytes longer, so that its child is 1 vB larger than the first.
    dear, dear_fee = (RATE + 2) * 1000, (RATE + 2) * (PARENT_VSIZE + CHILD_VSIZE + 1)
    with answering(scripted(os.urandom(32).hex(), vault)) as core:
        wallet = serve(operator, root, vault.sealed, core, dear_fee)
        try:
            # The floor, the parent's weight, the bytes each signature is longer, and what the child then pays, or
            # none when it is too heavy or its signature takes it above the ceiling.
            for core.floor, core.weight, core.longer, fee in (
                    (dear, 600, [7], None), (1000, limit + 1, [], None), (1000, limit, [], CHILD_FEE),
                    (RISEN, limit, [], RISEN_FEE), (1000, limit, [], RISEN_FEE), (dear, 600, [0, 3], dear_fee)):
                del core.packages[:]
                with socket.create_connection((l.HOST, port), timeout=30) as link:
                    status = export(link, credential, *session(link, vault, core.txid))
                event = json.loads(wallet.line())
                insist((status, paid(core)) == ((200, [fee]) if fee else (503, [])),
                       f"a parent of {core.weight} weight units at a floor of {core.floor} sat/kvB was answered "
                       f"{status}, its children paid {paid(core)}: {event}")
                insist(fee or ("404000 weight units" if core.weight > limit else "--max-child-fee") in event["reason"],
                       f"the package was refused for: {event}")
                insist(all(rest == [0] for _, *rest in core.packages),
                       "the package was submitted under Bitcoin Core's own feerate bound")
            # A guardian that received a PIN can make it any number of its parent and of its export (`OPR-8`).
            pin, script = 6900, core.script
            for reason, core.floor, core.weight, core.outputs, core.script, stated in (
                    ("lacks an exported output", 1000, 600, [AMOUNT], script, {"outputs": [[pin, AMOUNT]]}),
                    ("does not hold the stated amount", 1000, 600, [AMOUNT], script, {"outputs": [[0, pin]]}),
                    ("does not pay the sealed", 1000, 600, [1] * (pin + 1), "6a", {"outputs": [[pin, 1]]}),
                    ("--max-child-fee", 30_000, 600, [AMOUNT], script, {"fee": 30 * (PARENT_VSIZE + 94) - pin}),
                    ("too little for the child fee", 27_000, 600, [pin], script, {"outputs": [[0, pin]]}),
                    ("404000 weight units", 1000, 100 * pin - CHILD_WEIGHT, [AMOUNT], script, {})):
                core.txid = os.urandom(32).hex()
                with socket.create_connection((l.HOST, port), timeout=30) as link:
                    status = export(link, credential, *session(link, vault, core.txid), **stated)
                event = json.loads(wallet.line())
                insist(status == 503 and reason in event["reason"] and str(pin) not in event["reason"],
                       f"a refusal told a number of the caller: {event}")
        finally:
            wallet.kill()


def one_child(operator, root, vault, credential, port):
    """Exports whose child has more to pay for than the export says, each to a new wallet."""
    twice = RATE * (PARENT_VSIZE + (CHILD_WEIGHT + 4 * 41 + len(WITNESS) + 3) // 4)
    for name, outputs, exports, fees, relay, gone, wanted in (
            ("exports that name different outputs", [AMOUNT, AMOUNT // 2], [{"outputs": [[0, AMOUNT]]},
             {"outputs": [[1, AMOUNT // 2]]}], [0], 1000, False, [twice, twice]),
            ("an overstated fee", [AMOUNT], [{"fee": 50_000}], [0], 1000, False, [RATE * CHILD_VSIZE, CHILD_FEE]),
            ("a fee overstated by little", [AMOUNT], [{"fee": 100}], [0], 1000, False,
             [CHILD_FEE - 100, CHILD_FEE - 100 + CHILD_VSIZE]),
            ("a fee that is another one each time", [AMOUNT], [{"fee": 200}], [100, 0], 100, False,
             [CHILD_FEE - 200, CHILD_FEE - 100]),
            ("the least output that is not dust", [CHILD_FEE + 330], [{"outputs": [[0, CHILD_FEE + 330]]}], [0], 1000, False,
             [CHILD_FEE]),
            ("a risen floor", [AMOUNT], [{}, {}], [0], 5000, False, [CHILD_FEE, CHILD_FEE + 5 * CHILD_VSIZE]),
            ("a risen floor and no earlier child", [AMOUNT], [{}, {}], [0], 5000, True, [CHILD_FEE, RISEN_FEE])):
        with answering(scripted(os.urandom(32).hex(), vault)) as core:
            core.outputs, core.fees, core.relay = outputs, list(fees), relay
            wallet = serve(operator, root, vault.sealed, core, 2 * CHILD_FEE)
            try:
                answers = []
                for parent in exports:
                    with socket.create_connection((l.HOST, port), timeout=30) as link:
                        answers.append(export(link, credential, *session(link, vault, core.txid), **parent))
                    said = wallet.line()
                    if "floor" in name:
                        core.floor = RISEN
                    if gone:
                        core.resident.clear()
                status = 503 if "each time" in name else 200
                insist((answers, paid(core)) == ([status] * len(exports), wanted),
                       f"the child for {name}: HTTP {answers}, children paid {paid(core)} and not {wanted}: {said}")
            finally:
                wallet.kill()


def time_locks(node, operator, root, inventory, port, auth):
    """An escape wallet that can only spend behind a time lock is refused at the start, before Bitcoin Core is
    asked for anything. One with a way around its lock is served."""
    for name, form in (("locked", "or_i(and_v(v:pk({}),after(900000)),and_v(v:pk({}),older(144)))"),
                       ("open", "or_i(and_v(v:pk({}),after(900000)),pk({}))")):
        (root / name).mkdir()
        with k.ceremony(root / name, node, operator, inventory, ports=l.available_ports(5),
                        backends=["127.0.0.1:8332"] * 5, secrets_for=lambda _: auth, escape_keys=2,
                        escape_operator={"endpoint": f"{l.HOST}:{port}", "recipient": 1},
                        escape_form=lambda keys, form=form: c.checksum(f"wsh({form.format(*keys)})")) as vault:
            pass
        with answering(Core(os.urandom(32).hex())) as core:
            wallet = launch(operator, root, vault.sealed, core, CHILD_FEE)
            try:
                said = wallet.process.stdout.readline() or wallet.process.stderr.read()
                insist((b"needs a time lock" in said and not core.methods) if name == "locked" else b'"serving"' in said,
                       f"an escape wallet whose descriptor is {name} said {said}, and asked {core.methods}")
            finally:
                wallet.kill()


def real_package(operator, root, vault, credential, port, core):
    """A real Bitcoin Core whose mempool minimum is above the flag takes the package, and again on a repeated
    export. Its wallet holds two of the three escape keys."""
    with core.running():
        k.escape_keys(core, "escape", *vault.destinations[:3])
        coin = core("listunspent", wallet="miner")[0]
        address = core("deriveaddresses", vault.manifest["escape_descriptor"], [0, 0])[0]
        amount = int(coin["amount"] * COIN) - 300
        raw = core("createrawtransaction", [{"txid": coin["txid"], "vout": coin["vout"]}], {address: j.Decimal(amount) / COIN})
        text = core("signrawtransactionwithwallet", raw, wallet="miner")["hex"]
        parent = core("decoderawtransaction", text)
        wallet = serve(operator, root, vault.sealed, core, 100_000)
        try:
            for _ in range(2):
                with socket.create_connection((l.HOST, port), timeout=30) as link:
                    status = export(link, credential, *session(link, vault, parent["txid"]), hex=text,
                                    vsize=parent["vsize"], fee=300, outputs=[[0, amount]])
                event = json.loads(wallet.line())
                insist(status == 200 and core.pool() == {parent["txid"], event["child"]},
                       f"Bitcoin Core did not take the package of a multisig escape wallet: {event}")
        finally:
            wallet.kill()


def session(link, vault, txid):
    """A session for one parent, and the wallet's answer that its export repeats."""
    asked = {"wallet_id": vault.manifest["wallet_id"], "recipient": 1, "txid": txid, "challenge": os.urandom(32).hex()}
    status, reply = post(link, "/session", asked)
    insist(status == 200, f"the escape wallet refused a proved session: {status}")
    return asked, reply["answer"]


def export(link, credential, asked, answer, **parent):
    return post(link, "/export", asked | {
        "answer": answer, "proof": escape_operator.mac(credential, "node", asked, answer),
        "hex": "00" * 60, "vsize": PARENT_VSIZE, "fee": 0, "outputs": [[0, AMOUNT]]} | parent)[0]


def owed_answer(operator, root, vault, credential, port):
    """`--connections 1` is reached by another caller while a proved export waits for Bitcoin Core: the
    program still answers and records that export before it ends."""
    txid = os.urandom(32).hex()
    with Core(txid) as core, ThreadPoolExecutor(1) as pool:
        worker = threading.Thread(target=core.serve_forever)
        worker.start()
        wallet = serve(operator, root, vault.sealed, core, CHILD_FEE, "--connections", "1")
        try:
            core.decodes.clear()
            with socket.create_connection((l.HOST, port), timeout=30) as link:
                status = pool.submit(export, link, credential, *session(link, vault, txid))
                until = time.monotonic() + 20
                while "decoderawtransaction" not in core.methods:
                    insist(time.monotonic() < until, "the export never reached Bitcoin Core")
                    time.sleep(0.01)
                with socket.create_connection((l.HOST, port), timeout=30) as other:
                    insist(post(other, "/export", {})[0] == 401, "an export without a session was taken")
                insist("before a session" in wallet.line().decode(), "the other caller was not recorded")
                # That connection is counted after its record is written. Only then could the program end too early.
                time.sleep(1)
                insist(wallet.process.poll() is None, "the escape wallet ended while an export was owed its answer")
                core.decodes.set()
                insist(status.result() == 503, "the export's answer is not the refusal of its package")
            lines = [wallet.line().decode() for _ in range(2)]
            # The other caller's connection is counted after its record is written, so perhaps not yet here.
            insist("export not packaged" in lines[0] and txid not in lines[0]
                   and lines[1] in ("served 1 connection(s)\n", "served 2 connection(s)\n")
                   and wallet.process.wait(timeout=10) == 0, f"the escape wallet ended without the export's record: {lines}")
        finally:
            core.decodes.set()
            wallet.kill()
            core.shutdown()
            worker.join(timeout=5)


def last_line(operator, root, vault, port):
    """The last line is checked like every other one. Here no byte more than the lines before it fits."""
    command = [operator, "escape-wallet", "serve", "--sealed", vault.sealed, "--credential", root / "credential.hex", "--core-auth",
               root / "core.auth", "--wallet", "escape", "--package-feerate", str(RATE), "--max-child-fee", "1", "--connections", "1"]
    out, size = root / "served", None
    with answering(Core(os.urandom(32).hex())) as core:
        for code in (0, 1):
            capped = size and (lambda: (signal.signal(signal.SIGXFSZ, signal.SIG_IGN), resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))))
            with out.open("wb") as stream:
                wallet = subprocess.Popen([*command, "--core", f"{l.HOST}:{core.server_port}"], cwd=root, env={}, stdout=stream,
                                          stderr=subprocess.PIPE, restore_signals=False, preexec_fn=capped)
            try:
                until = time.monotonic() + 20
                while b"\n" not in out.read_bytes():
                    insist(time.monotonic() < until and wallet.poll() is None, "escape-wallet serve did not start")
                    time.sleep(0.01)
                with socket.create_connection((l.HOST, port), timeout=30) as link:
                    insist(post(link, "/export", {})[0] == 401, "an export without a session was taken")
                _, said = wallet.communicate(timeout=20)
            finally:
                wallet.kill()
            insist(wallet.returncode == code and (b"cannot write the record" in said) is bool(code),
                   f"a last line that was {'lost' if code else 'written'}: exit {wallet.returncode}: {said}")
            size = size or out.read_bytes().index(b"served ")


def memory(operator, root, sealed, port):
    """The wallet's memory while an export lacks its last byte, and once the caller has gone. A hardened process
    can be read only with the capability that this run has in a user namespace of its own."""
    credential, text = bytes.fromhex((root / "credential.hex").read_text()), os.urandom(32).hex()
    patterns = {"credential": [credential, credential.hex().encode(), heap.boxed(credential)], "request": [text.encode()]}
    vault = SimpleNamespace(manifest=json.loads((sealed / "manifest.json").read_text()))
    with answering(Core(text)) as core:
        wallet = serve(operator, root, sealed, core, CHILD_FEE)
        try:
            with socket.create_connection((l.HOST, port), timeout=30) as link:
                session(link, vault, os.urandom(32).hex())
                link.sendall(request("/export", {"hex": text})[:-1])
                found, locked, end = set(), set(), time.monotonic() + 8
                while "request" not in found | locked and time.monotonic() < end:
                    found, _ = heap.scan(wallet.process.pid, patterns, locked, flags=("lo", "dd"))
                insist((found, locked) == (set(), set(patterns)),
                       f"the escape wallet holds outside locked memory {sorted(found)}, and inside {sorted(locked)}")
            wallet.line()
            locked = set()
            found, _ = heap.scan(wallet.process.pid, patterns, locked, flags=("lo", "dd"))
            insist((found, locked) == (set(), {"credential"}), f"the escape wallet kept {sorted(found | locked)} of a lost request")
        finally:
            wallet.kill()


def request(path, body):
    data = json.dumps(body, separators=(",", ":")).encode()
    return (f"POST {path} HTTP/1.1\r\nHost: {l.HOST}\r\nContent-Type: application/json\r\n"
            f"Content-Length: {len(data)}\r\n\r\n".encode() + data)


def post(link, path, body):
    link.sendall(request(path, body))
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


def member_binding(operator, root, vault, credential, port, inventory):
    """The routable form: TLS under the pinned key, members' nodes only."""
    made = k.run([operator, "escape-wallet", "init", "--out", root / "tls-wallet"], cwd=root).stdout.split()
    (root / "there").mkdir()
    again = subprocess.run([operator, "escape-wallet", "init", "--out", root / "there"], cwd=root, env={}, capture_output=True, timeout=30)
    insist(again.returncode == 1 and b"cannot make the new folder" in again.stderr and not any((root / "there").iterdir()),
           f"escape-wallet init took a folder that was there: {again}")
    seed = root / "tls-wallet" / "tls-seed.hex"
    inventory.append(bytes.fromhex(seed.read_text().strip()))
    sealed = root / "tls-sealed"
    shutil.copytree(vault.sealed, sealed)
    template = (sealed / "configuration.toml").read_text()
    start = template.index("[escape_operator]")
    end = template.index("\n[", start + 1)
    # The wallet reads its endpoint, recipient and pinned key from node 0's template alone.
    (sealed / "configuration.toml").write_text(
        template[:start] + f'[escape_operator]\nrecipient = 1\nendpoint = "192.0.2.10:{port}"\n'
        f'tls_pubkey_hex = "{made[1].decode()}"\n' + template[end:])
    manifest = vault.manifest["manifest_hash"]
    callers = {
        "no certificate": None,
        "an unbound certificate": t.Identity(root, "unbound"),
        "a certificate bound to a key the manifest does not seal": t.Identity(
            root, "stranger", manifest, t.CHANNEL, c.secret(inventory)),
        "the coordinator's certificate": t.Identity(root, "coordinator", manifest, t.COORDINATOR, vault.coordinator),
    }
    with Core(os.urandom(32).hex()) as core:
        worker = threading.Thread(target=core.serve_forever)
        worker.start()
        wallet = serve(operator, root, sealed, core, CHILD_FEE, "--tls-seed", seed, "--listen", f"{l.HOST}:{port}")
        try:
            for name, identity in callers.items():
                context = t.context(identity.file if identity else None)
                with socket.create_connection((l.HOST, port), timeout=30) as plain:
                    try:
                        with context.wrap_socket(plain) as secure:
                            secure.sendall(b"POST /session HTTP/1.1\r\nContent-Length: 2\r\n\r\n{}")
                            answer = secure.recv(4096)
                    except (ssl.SSLError, ConnectionError):
                        answer = b""
                event = json.loads(wallet.line())
                insist(answer == b"" and event == {
                    "event": "refused", "reason": "the client certificate is not bound to a sealed member's channel key"},
                    f"escape-wallet serve took {name}: {event}")
        finally:
            wallet.kill()
            core.shutdown()
            worker.join(timeout=5)
    insist(set(core.methods) == {"getwalletinfo"}, f"a refused caller reached Bitcoin Core: {core.methods}")


def check(root, node, operator, inventory):
    port = l.available_ports(1)[0]
    credential = c.secret(inventory, 32)
    c.write_private(root / "credential.hex", credential.hex() + "\n")
    core = j.Core(root, inventory)
    core.network += f"minrelaytxfee={(RATE + 10) / 100_000}\n"
    core.server_port = core.rpc
    c.write_private(root / "core.auth", f"fixture:{core.password}\n")
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16).hex().encode()).decode(), "credential_hex": credential.hex()}
    (root / "vault").mkdir()
    vault = k.ceremony(root / "vault", node, operator, inventory, ports=l.available_ports(5),
                       backends=["127.0.0.1:8332"] * 5, secrets_for=lambda _: auth,
                       escape_operator={"endpoint": f"{l.HOST}:{port}", "recipient": 1}, escape_keys=3)
    with vault:
        pass
    child_fee_ceiling(operator, root, vault, credential, port)
    packages(operator, root, vault, credential, port)
    one_child(operator, root, vault, credential, port)
    time_locks(node, operator, root, inventory, port, auth)
    real_package(operator, root, vault, credential, port, core)
    nested = subprocess.run(["unshare", "--user", "--map-root-user", sys.executable, "-I", __file__, operator, root,
                             vault.sealed, str(port)], capture_output=True, text=True, timeout=90)
    insist(nested.returncode == 0, nested.stderr.strip().removeprefix("kit: "))
    owed_answer(operator, root, vault, credential, port)
    last_line(operator, root, vault, port)
    member_binding(operator, root, vault, credential, port, inventory)
    print("escape wallet: child fee ceiling, packages, a real multisig package, answers owed at --connections and member-bound TLS callers: PASS")


if __name__ == "__main__":
    try:
        memory(*map(Path, sys.argv[1:4]), int(sys.argv[4]))
    except ValueError as error:
        raise SystemExit(f"kit: {error}")
