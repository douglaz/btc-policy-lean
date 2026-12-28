"""`btc-policy-operator escape-wallet serve` against a scripted Bitcoin Core.

Two refusals of `OPR-86` and `OPR-91` that need no chain. A child that would pay more than
`--max-child-fee` at the package feerate is refused before the wallet is asked for an address,
before any signature and before any submission; at the ceiling itself the wallet goes on to ask.
With `--connections`, the program ends only once every proved export has its answer and its record.
On a routable endpoint only a caller whose certificate is bound to a member's sealed channel key
is served: no certificate, an unbound one, one bound to a key the manifest does not seal and the
coordinator's own binding are each refused before a request is read. The member-bound session
itself runs in the operator drill, where the guardians' nodes export to the wallet."""

import base64
from concurrent.futures import ThreadPoolExecutor
import http.server
import json
import os
from pathlib import Path
import select
import shutil
import socket
import ssl
import sys
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import escape_operator
import kit as k
import lifecycle as l
import tls as t
from ceremony import insist

RATE = 20
PARENT_VSIZE = 150
# The child the wallet builds for one exported output: 54 + 68 vB, at RATE with the parent.
CHILD_FEE = RATE * (PARENT_VSIZE + 54 + 68)
AMOUNT = 100_000


class Core(http.server.ThreadingHTTPServer):
    """Answers the wallet's startup check and decodes one parent. Every method asked is kept."""

    def __init__(self, txid, script=""):
        super().__init__((l.HOST, 0), CoreHandler)
        self.txid = txid
        self.script = script
        self.methods = []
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
                result = (f'{{"txid":"{self.server.txid}","vsize":{PARENT_VSIZE},"vout":[{{"value":0.00100000,'
                          f'"n":0,"scriptPubKey":{{"hex":"{self.server.script}"}}}}]}}')
            else:
                result = None
            fields = f'"result":{result}' if result else '"error":{"code":-32601}'
            replies.append(f'{{"jsonrpc":"2.0","id":{json.dumps(row["id"])},{fields}}}')
        data = (f"[{','.join(replies)}]" if isinstance(rows, list) else replies[0]).encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(data)


def serve(operator, root, sealed, core, ceiling, *extra):
    auth = root / "core.auth"
    if not auth.exists():
        c.write_private(auth, "fixture:" + os.urandom(16).hex() + "\n")
    child = l.Node([operator, "escape-wallet", "serve", "--sealed", sealed, "--credential", root / "credential.hex",
                    "--core", f"{l.HOST}:{core.server_port}", "--core-auth", auth, "--wallet", "escape",
                    "--package-feerate", str(RATE), "--max-child-fee", str(ceiling), *extra], root)
    insist(json.loads(child.line())["event"] == "serving", "escape-wallet serve did not start")
    return child


def child_fee_ceiling(operator, root, vault, credential, port):
    """An export whose child needs one sat more than the ceiling is refused before any wallet
    call. At the ceiling the wallet goes on to ask Core for an address. A caller that connected
    first and says nothing holds up neither."""
    txid = os.urandom(32).hex()
    with Core(txid, "0014" + c.hash160(vault.destinations[0].points[1]).hex()) as core:
        worker = threading.Thread(target=core.serve_forever)
        worker.start()
        try:
            for ceiling, refused in ((CHILD_FEE - 1, True), (CHILD_FEE, False)):
                del core.methods[:]
                wallet = serve(operator, root, vault.sealed, core, ceiling)
                try:
                    with socket.create_connection((l.HOST, port), timeout=30) as silent, \
                            socket.create_connection((l.HOST, port), timeout=30) as link:
                        proved = session(link, vault, txid)
                        # The wallet hangs up on the silent caller after five seconds, so it is still served.
                        insist(not select.select([silent], [], [], 0)[0], "a silent caller held up a guardian's session")
                        status = export(link, credential, *proved)
                    events = [json.loads(wallet.line()) for _ in range(2)]
                    event = next(row for row in events if row["reason"].startswith("export "))
                finally:
                    wallet.kill()
                above = f"needs a {CHILD_FEE} sat child fee, above --max-child-fee {ceiling}"
                insist(status == 503 and event["event"] == "refused", f"the export at ceiling {ceiling} was answered {status}")
                insist((above in event["reason"]) == refused, f"ceiling {ceiling}: {event['reason']}")
                asked = set(core.methods) - {"getwalletinfo", "decoderawtransaction"}
                if refused:
                    insist(not asked, f"the wallet called {sorted(asked)} for a child above its ceiling")
                else:
                    insist("getnewaddress" in asked, "the wallet stopped before its address at the ceiling")
        finally:
            core.shutdown()
            worker.join(timeout=5)


def session(link, vault, txid):
    """A session for one parent, and the wallet's answer that its export repeats."""
    asked = {"wallet_id": vault.manifest["wallet_id"], "recipient": 1, "txid": txid, "challenge": os.urandom(32).hex()}
    status, reply = post(link, "/session", asked)
    insist(status == 200, f"the escape wallet refused a proved session: {status}")
    return asked, reply["answer"]


def export(link, credential, asked, answer):
    return post(link, "/export", asked | {
        "answer": answer, "proof": escape_operator.mac(credential, "node", asked, answer),
        "hex": "00" * 60, "vsize": PARENT_VSIZE, "fee": 0, "outputs": [[0, AMOUNT]]})[0]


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
                core.decodes.set()
                insist(status.result() == 503, "the export's answer is not the refusal of its package")
            lines = [wallet.line().decode() for _ in range(2)]
            insist(f"export for {txid} not packaged" in lines[0] and lines[1] == "served 2 connection(s)\n"
                   and wallet.process.wait(timeout=10) == 0, f"the escape wallet ended without the export's record: {lines}")
        finally:
            core.decodes.set()
            wallet.kill()
            core.shutdown()
            worker.join(timeout=5)


def post(link, path, body):
    data = json.dumps(body, separators=(",", ":")).encode()
    link.sendall(f"POST {path} HTTP/1.1\r\nHost: {l.HOST}\r\nContent-Type: application/json\r\n"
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


def member_binding(operator, root, vault, credential, port, inventory):
    """The routable form: TLS under the pinned key, members' nodes only."""
    made = k.run([operator, "escape-wallet", "init", "--out", root / "tls-wallet"], cwd=root).stdout.split()
    seed = root / "tls-wallet" / "tls-seed.hex"
    inventory.append(bytes.fromhex(seed.read_text().strip()))
    sealed = root / "tls-sealed"
    shutil.copytree(vault.sealed, sealed)
    template = (sealed / "node-0.toml").read_text()
    start = template.index("[escape_operator]")
    end = template.index("\n[", start + 1)
    # The wallet reads its endpoint, recipient and pinned key from node 0's template alone.
    (sealed / "node-0.toml").write_text(
        template[:start] + f'[escape_operator]\nrecipient = 1\nendpoint = "192.0.2.10:{port}"\n'
        f'credential_hex = "REPLACE-ON-THE-GUARDIAN:64-hex-shared-with-the-escape-wallet"\n'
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
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode(), "credential_hex": credential.hex()}
    (root / "vault").mkdir()
    vault = k.ceremony(root / "vault", node, operator, inventory, ports=l.available_ports(5),
                       backends=["127.0.0.1:8332"] * 5, secrets_for=lambda _: auth,
                       escape_operator={"endpoint": f"{l.HOST}:{port}", "recipient": 1})
    with vault:
        pass
    child_fee_ceiling(operator, root, vault, credential, port)
    owed_answer(operator, root, vault, credential, port)
    member_binding(operator, root, vault, credential, port, inventory)
    print("escape wallet: child fee ceiling, answers owed at --connections and member-bound TLS callers: PASS")
