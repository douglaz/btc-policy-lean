"""Drive the installed ingress and the test-only lifecycle fault worker."""
import argparse
import atexit
import base64
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager, suppress
import errno
import fcntl
import http.client
import http.server
import json
import os
from pathlib import Path
import re
import secrets
import select
import shutil
import socket
import stat
import struct
import subprocess
import sys
import threading
from time import monotonic, sleep, time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import setup_wire as setup

HOST = "127.0.0.1"
WEAK_COST_WARNING = (b"WARNING: weak PIN digest cost (--allow-weak-kdf): "
                     b"test guardians only\n")


def le(value, width):
    return value.to_bytes(width, "little")


def compact(size):
    return bytes([size]) if size < 0xfd else b"\xfd" + le(size, 2)


def blob(value):
    return compact(len(value)) + value


def hash256(value):
    return c.sha256(c.sha256(value))


def txout(amount, script):
    return le(amount, 8) + blob(script)


def psbt_map(entries):
    return b"".join(blob(key) + blob(value) for key, value in entries) + b"\0"
BIN = Path(__file__).resolve().parents[2] / ".lake/build/bin"


def available_ports(count):
    """Reserve the full group together so the kernel cannot repeat a port within it."""
    with ExitStack() as listeners:
        ports = []
        for _ in range(count):
            listener = listeners.enter_context(socket.socket())
            listener.bind((HOST, 0))
            ports.append(listener.getsockname()[1])
        return ports


def loopback_up():
    """Bring up the loopback device of a private network namespace."""
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:
        flags = struct.unpack("16sH14x", fcntl.ioctl(probe, 0x8913, struct.pack("16sH14x", b"lo", 0)))[1]
        fcntl.ioctl(probe, 0x8914, struct.pack("16sH14x", b"lo", flags | 1))


def port():
    return available_ports(1)[0]


# The shim's report of a wipe that it left out. A node that prints it has lost a wipe of its own.
CONSTANT_WIPE = b"a wipe reached a constant of the program\n"


class Node:
    def __init__(self, args, cwd, typed=None, env=None, stderr=subprocess.PIPE):
        self.process = subprocess.Popen(args, cwd=cwd, env=env or {}, bufsize=0,
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr)
        self.output = bytearray()
        self.display_thread = None
        if typed is not None:
            self.process.stdin.write(typed)
            self.process.stdin.close()

    def line(self, deadline=30, report_failure=True):
        end = monotonic() + deadline
        while b"\n" not in self.output:
            ready, _, _ = select.select([self.process.stdout], [], [], max(0, end-monotonic()))
            c.insist(ready, "node readiness timed out")
            data = os.read(self.process.stdout.fileno(), 4096)
            if not data:
                status = self.process.wait(timeout=5)
                startup = report_failure and self.process.stderr and re.fullmatch(
                    rb"backend check failed Node\.Http\.Failure\.([a-z]+)\n", self.process.stderr.read(256))
                detail = " at " + startup[1].decode() if startup else ""
                raise ValueError(f"node exited {status} before expected readiness{detail}")
            self.output.extend(data)
        end = self.output.index(b"\n") + 1
        line = bytes(self.output[:end])
        del self.output[:end]
        return line

    def fixture_line(self, expected):
        line = self.line()
        failure = b"fixture failure: "
        if line.startswith(failure):
            raise ValueError(line[len(failure):].decode().strip())
        c.insist(line == expected, "unexpected lifecycle fixture output")

    def follow_display(self):
        """Drain public output after the caller has taken the one-time pairing code."""
        self.public_lines = deque(maxlen=1024)
        self.display_ready = threading.Event()
        self.display_serving = False

        def follow():
            try:
                while True:
                    line = self.line(3600, report_failure=False)
                    self.public_lines.append(line)
                    if line == b"serving point reached\n":
                        self.display_serving = True
                        self.display_ready.set()
            except (ValueError, OSError):
                pass
            finally:
                self.display_ready.set()

        self.display_thread = threading.Thread(target=follow, daemon=True)
        self.display_thread.start()

    def serving_line(self, deadline=30):
        c.insist(self.display_ready.wait(deadline) and self.display_serving, "guardian did not reach its serving point")

    def kill(self):
        if self.process.poll() is None:
            self.process.kill()
        self.process.wait(timeout=15)
        if self.display_thread is not None:
            self.display_thread.join(timeout=5)
        LIVE_GUARDIANS.discard(self)
        said = b""
        if self.process.stderr is not None and not self.process.stderr.closed:
            os.set_blocking(self.process.stderr.fileno(), False)
            said = self.process.stderr.read(1 << 20) or b""
        for stream in (self.process.stdin, self.process.stdout, self.process.stderr):
            if stream is not None:
                stream.close()
        c.insist(CONSTANT_WIPE not in said, "the node wiped a constant of the program")

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.kill()


# A strong set: a guardian the test dropped still runs until it is stopped here.
LIVE_GUARDIANS = set()


def stop_guardians():
    """Ends every guardian process this test started that still runs."""
    for guardian in list(LIVE_GUARDIANS):
        guardian.kill()


@contextmanager
def stopping_guardians():
    """Stops every guardian when the block ends, before its folders are wiped."""
    try:
        yield
    finally:
        stop_guardians()


atexit.register(stop_guardians)


class Guardian(Node):
    """A guardian from its pairing code to serving on the same port."""

    def __init__(self, binary, folder, endpoints, backend, *, flags=("--allow-weak-kdf",), wrap=list,
                 command=None, extra_input=b"", escape=None, listen=None, stderr=subprocess.PIPE):
        folder.mkdir(mode=0o700, exist_ok=True)
        self.binary, self.folder, self.wrap = binary, folder, wrap
        self.endpoints, self.backend, self.flags, self.escape, self.listen = endpoints, backend, flags, escape, listen
        args = [*(command or [binary]), "--backend", backend["rpc_addr"], *flags]
        for endpoint in endpoints:
            args.extend(["--endpoint", endpoint])
        if listen is not None:
            args += ["--listen-addr", listen]
        if escape is not None:
            args += ["--escape-credential"]
        typed = base64.b64decode(backend["auth"]) + b"\n"
        if escape is not None:
            typed += escape.encode() + b"\n"
        super().__init__(wrap(args), folder, typed + extra_input, stderr=stderr)
        LIVE_GUARDIANS.add(self)
        self.code = self.line(deadline=65).decode().strip()
        setup.code_parts(self.code)
        self.follow_display()
        c.insist(not any(folder.iterdir()), "guardian wrote a file during setup")

    def pair(self, scalar):
        self.setup = setup.Client(self.code, scalar)
        bundle = self.setup.pair()
        self.parent_pubkey, self.signing_pubkey, self.channel_pubkey = (
            bundle[name] for name in ("parent_pubkey", "signing_pubkey", "channel_pubkey"))
        return bundle

    def endorse(self, manifest, node, configuration):
        return self.setup.endorse(configuration)["endorsement"]

    def start(self, configuration, pins, attempt, bearer=None):
        c.insist(self.setup.prepare(configuration, pins, attempt, bearer) == {"ready": attempt}, "prepare attempt differs")
        c.insist(self.setup.start(attempt) == {"started": attempt}, "start attempt differs")

    def replacement(self, folder):
        return Guardian(self.binary, folder, self.endpoints, self.backend, flags=self.flags, wrap=self.wrap,
                        escape=self.escape, listen=self.listen)


class HeldGuardian(Guardian):
    """A node-test guardian whose parent draw is known to its test."""

    def __init__(self, folder, parent, *, limits=(), body_millis=None, **options):
        self.scalar = c.guardian_steps(parent)[1]
        args = [options.pop("test", BIN / "node-test"), "guardian"]
        args += ([str(len(limits)), *map(str, limits)] if body_millis is None else
                 ["body-window", str(body_millis)])
        super().__init__(folder=folder, command=args, extra_input=parent.hex().encode() + b"\n", **options)


def guardians(root, binary, inventory, *, held=(), wrap=lambda index: list, name="guardian",
              flags=("--allow-weak-kdf",), limits=(), body_millis=None, escape=None, listen=lambda index, port: None):
    def spawn(index, _, endpoints, backend, coordinator):
        folder = root / f"{name}-{index}"
        options = dict(binary=binary, test=binary.with_name("node-test"), endpoints=endpoints, backend=backend,
                       wrap=wrap(index), flags=flags,
                       escape=escape, listen=listen(index, int(endpoints[0].rsplit(":", 1)[1])))
        if index in held:
            guardian = HeldGuardian(folder, c.held_parent(inventory), limits=limits, body_millis=body_millis, **options)
        else:
            del options["test"]
            guardian = Guardian(folder=folder, **options)
        guardian.pair(coordinator)
        return guardian
    return spawn


def connect(port_number):
    """The harness's connection to the node that listens on `port_number`."""
    return http.client.HTTPConnection(HOST, port_number, timeout=15)


def request(port_number, method, path, body=None, headers=None):
    client = connect(port_number)
    try:
        client.request(method, path, body, headers or {})
        result = client.getresponse()
        c.insist(result.getheader("Content-Type") == "application/json", "response content type")
        return result.status, result.read()
    finally:
        client.close()


def read_surface(port_number, path):
    status, body = request(port_number, "GET", path)
    c.insist(status == 200, "read surface HTTP status")
    return json.loads(body)


# A routable node adds `peers`.
HEALTH = {"serving", "locked_down", "last_deadline_tick", "setup_attempt", "vault_wallet_serving",
          "vault_chain_sync", "history_used"}
CHAIN_STATES = ("ready", "stalled", "scanning", "catching_up", "never_synced")


def check_health(health, locked, wallet=None):
    c.insist(set(health) == HEALTH and health["serving"] is True and re.fullmatch("[0-9a-f]{64}", health["setup_attempt"]) is not None,
             "health serving fields")
    tick = health["last_deadline_tick"]
    c.insist(type(tick) is int and tick > 0 and tick % 10 == 0 and health["locked_down"] is locked,
             "health heartbeat or latch")
    c.insist(type(health["vault_wallet_serving"]) is bool and
             (wallet is None or health["vault_wallet_serving"] is wallet), "health wallet flag")
    c.insist(type(health["history_used"]) is int and health["history_used"] in (0, 50, 80, 95),
             "health history level")
    chain = health["vault_chain_sync"]
    percent = chain.get("percent")
    c.insist(set(chain) == {"state", "percent", "automatic_escape_chain_ready"} and chain["state"] in CHAIN_STATES and
             chain["automatic_escape_chain_ready"] is (chain["state"] == "ready") and
             (percent is None or type(percent) is int and 0 <= percent <= 100 and chain["state"] in ("scanning", "stalled")),
             f"health chain sync {chain}")


def low_s(scalar, digest):
    signature = c.key(scalar).sign(digest, c.ec.ECDSA(c.utils.Prehashed(c.hashes.SHA256())))
    r, s = c.utils.decode_dss_signature(signature)
    return c.utils.encode_dss_signature(r, min(s, c.ORDER-s))


def signed(vault, kind, *, nonce=None, expiry=None, version=1, primary="", escape="", pin=b""):
    """A revision-5 request in canonical field order, signed over the WIR-21 digest."""
    nonce = secrets.token_hex(32) if nonce is None else nonce
    expiry = int(time()) + 550 if expiry is None else expiry
    framed = lambda data: le(len(data), 4) + data
    wallet = bytes.fromhex(vault.manifest["wallet_id"])
    data = wallet + le(5, 4) + bytes([1 if kind == "spend" else 2]) + framed(primary.encode())
    fields = {kind: primary}
    if kind == "spend":
        data += framed(escape.encode()) + framed(pin)
        fields |= {"escape": escape, "pin": pin.decode("ascii")}
    data += framed(nonce.encode()) + le(expiry, 8) + le(version, 4)
    fields |= {"nonce": nonce, "expiry": expiry, "policy_version": version}
    fields["coord_sig"] = low_s(vault.coordinator, c.tagged("btc-policy/coord-request/v0", data)).hex()
    return json.dumps({kind: fields}, separators=(",", ":")).encode()


def sign(port_number, body):
    """The node's answer to a /sign request. `API-4`: the node goes on with a request that outlived the handler's
    deadline, and holds its permit. The same request again gets its answer, which a busy machine needs."""
    end = monotonic() + 60
    while True:
        status, answer = request(port_number, "POST", "/sign", body, {"Content-Type": "text/plain"})
        if status not in (408, 429) or monotonic() >= end:
            return status, answer
        sleep(1)


def verdict(port_number, body, code, check, detail=None):
    status, answer = sign(port_number, body)
    c.insist(status == 200, f"policy reply had the wrong HTTP status: {status}")
    policy = json.loads(answer).get("refusal", {})
    c.insist((policy.get("code"), policy.get("check")) == (code, check),
             f"unexpected policy verdict for {check}")
    if detail is not None:
        c.insist(policy.get("detail") == detail, f"unexpected policy detail for {check}")


def tx_bytes(prev, sequence, outputs):
    return le(2, 4) + b"\x01" + prev + b"\x00" + sequence + bytes([len(outputs)]) + b"".join(outputs) + le(0, 4)


def psbt(vault, ws, txid, index, value, outputs):
    prev = bytes.fromhex(txid)[::-1] + le(index, 4)
    sequence = le(0xFFFFFFFD, 4)
    tx = tx_bytes(prev, sequence, outputs)
    stack = blob(ws)
    digest = hash256(le(2, 4) + hash256(prev) + hash256(sequence) + prev + stack +
                     le(value, 8) + sequence + hash256(b"".join(outputs)) + le(0, 4) + le(1, 4))
    signature = low_s(vault.user, digest) + b"\x01"
    user = c.public(vault.user)
    script = b"\x00\x20" + c.sha256(ws)
    encoded = base64.b64encode(b"psbt\xff" + psbt_map([(b"\x00", tx)]) +
                            psbt_map([(b"\x01", txout(value, script)), (b"\x03", le(1, 4)),
                                      (b"\x05", ws), (b"\x02" + user, signature)]) +
                            b"\x00" * len(outputs)).decode()
    return encoded


def witness(vault):
    user, *keys = [bytes.fromhex(k) for k in re.findall(
        r"[0-9a-f]{66}", vault.manifest["vault_descriptor"])]
    def push(point):
        return b"\x21" + point
    nodes, recovery = keys[:-3], keys[-3:]
    return (b"\x63" + push(user) + b"\xad" + bytes([0x50 + (len(nodes) + 1) // 2]) + b"".join(map(push, nodes))
            + bytes([0x50 + len(nodes)]) + b"\xae\x67\x03" + le(vault.manifest["recovery_timelock"], 3) + b"\xb2\x69\x52"
            + b"".join(map(push, recovery)) + b"\x53\xae\x68")


def capped_refresh(port_number, vault, txid):
    """A full batch at exactly the fee cap, each user signature a byte below the longest, which a
    composer cannot know. The guardian takes it, and refuses one satoshi more (SPN-47, CHN-34)."""
    ws, value = witness(vault), 100000000
    script = b"\x00\x20" + c.sha256(ws)
    prevs = [bytes.fromhex(txid)[::-1] + le(index, 4) for index in range(1, 25)]
    sequence = le(0xFFFFFFFD, 4)
    # 3-of-5: 73 t + 34 n + 232 weight units of witness for each input.
    size = (4 * (8 + 1 + 41 * 24 + 1 + 43) + 2 + 24 * 621 + 3) // 4
    for fee, taken in ((c.FIXTURES["refresh_max_feerate"] * size + 1, False), (c.FIXTURES["refresh_max_feerate"] * size, True)):
        output = txout(24 * value - fee, script)
        tx = le(2, 4) + b"\x18" + b"".join(prev + b"\0" + sequence for prev in prevs) + b"\1" + output + le(0, 4)
        maps = []
        for prev in prevs:
            digest = hash256(le(2, 4) + hash256(b"".join(prevs)) + hash256(sequence * 24) + prev + blob(ws) +
                             le(value, 8) + sequence + hash256(output) + le(0, 4) + le(1, 4))
            while len(signature := low_s(vault.user, digest) + b"\x01") != 71:
                pass
            maps.append(psbt_map([(b"\x01", txout(value, script)), (b"\x02" + c.public(vault.user), signature)]))
        encoded = base64.b64encode(b"psbt\xff" + psbt_map([(b"\0", tx)]) + b"".join(maps) + b"\0").decode()
        body = signed(vault, "refresh", primary=encoded)
        if taken:
            status, answer = request(port_number, "POST", "/sign", body)
            c.insist(status == 200 and set(json.loads(answer)) == {"accepted"}, "a full Refresh batch at the fee cap was refused")
        else:
            verdict(port_number, body, "REFRESH_FEE_EXCEEDS_CAP", "refresh_fee_cap")


def refusal_checks(port_number, vault, txid, n, value, *, refresh_signs):
    for method, path, expected in (("GET", "/unknown", 404), ("GET", "/sign", 405),
                                   ("GET", "/channel", 405), ("POST", "/events", 405),
                                   ("POST", "/healthz", 405), ("POST", "/pending", 405),
                                   # API-3: only /events takes a query, and an empty one is a query.
                                   ("GET", "/healthz?", 404), ("GET", "/healthz?x=1", 404),
                                   ("GET", "/pending?x=1", 404), ("POST", "/sign?x=1", 404),
                                   ("POST", "/channel?x=1", 404)):
        c.insist(request(port_number, method, path) == (expected, b""), "route or method refusal")
    c.insist(request(port_number, "POST", "/sign", b"{")[0] == 400, "malformed request")
    status, _ = request(port_number, "POST", "/sign", b"", {"Content-Length": "1048577"})
    c.insist(status == 413, "oversize gate did not precede body read")
    with socket.create_connection((HOST, port_number), timeout=10) as socket_client:
        socket_client.sendall(b"POST /sign HTTP/1.1\r\nContent-Length: 42\r\n\r\n{")
        socket_client.shutdown(socket.SHUT_WR)
        c.insist(b" 400 " in socket_client.recv(256), "short body refusal")

    ws = witness(vault)
    escape = b"\x00\x14" + c.hash160(vault.destinations[0].points[1])
    hot = b"\x00\x14" + c.hash160(vault.destinations[1].points[1])
    vscript = b"\x00\x20" + c.sha256(ws)
    escape_psbt = psbt(vault, ws, txid, n, value, [txout(value-10000, escape)])
    bodies = {
        "refresh": psbt(vault, ws, txid, n, value, [txout(value-10000, vscript)]),
        "spend": psbt(vault, ws, txid, n, value, [txout(1000000, hot), txout(value-1010000, vscript)]),
    }
    now = int(time())
    for kind, primary in bodies.items():
        options = {"nonce": secrets.token_hex(32), "expiry": now + 550, "primary": primary}
        if kind == "spend":
            options |= {"escape": escape_psbt, "pin": vault.pins[0]}
        verdict(port_number, signed(vault, kind, version=2, **options), "PSBT_INCONSISTENT", "policy_version")
        correct = signed(vault, kind, **options)
        if kind == "refresh" and not refresh_signs:
            verdict(port_number, correct, "REFRESH_TOO_SOON", "refresh_min_interval")
        else:
            # Sent as a second begins, so that no second ends on the way and the Hold below is one exact number.
            sleep(-time() % 1)
            sent = int(time())
            status, answer = request(port_number, "POST", "/sign", correct)
            answered = int(time())
            response = json.loads(answer)
            if status != 200 or set(response) != {"accepted"}:
                code = response.get("refusal", {}).get("code", "HTTP")
                check = response.get("refusal", {}).get("check", "status")
                raise ValueError(f"{kind} signing acceptance failed ({status} {code} {check})")
            row = response["accepted"]
            c.insist(set(row) == {"commitment_id", "first_seen", "remaining_secs"} and
                     re.fullmatch("[0-9a-f]{64}", row["commitment_id"]) is not None and
                     sent <= row["first_seen"] <= answered,
                     "accepted reply contains unexpected fields or values")
            # SPN-34: the Hold runs from the registration. A machine too slow for one second leaves an interval,
            # and the ingress fixtures read the number at a known clock.
            hold, latest = (c.FIXTURES["hold_secs"], answered - row["first_seen"]) if kind == "spend" else (0, 0)
            c.insist(0 <= row["remaining_secs"] - hold <= latest, f"{kind} remaining_secs is {row['remaining_secs']}")
        verdict(port_number, correct, "NONCE_REPLAYED", "coord_nonce")

    refresh = bodies["refresh"]
    unsigned = json.loads(signed(vault, "refresh", primary=refresh))
    unsigned["refresh"]["coord_sig"] = "00"
    verdict(port_number, json.dumps(unsigned, separators=(",", ":")).encode(), "COORD_AUTH_INVALID", "coord_sig")
    # A canonical low-S DER signature by the coordinator over another request's digest.
    unsigned["refresh"]["coord_sig"] = json.loads(signed(vault, "refresh", primary=refresh))["refresh"]["coord_sig"]
    status, answer = request(port_number, "POST", "/sign", json.dumps(unsigned, separators=(",", ":")).encode())
    c.insist(status == 200 and json.loads(answer).get("refusal") == {
        "code": "COORD_AUTH_INVALID", "check": "coord_sig", "detail": "coordinator signature did not verify"},
        "coordinator signature over another request was admitted")
    verdict(port_number, signed(vault, "refresh", expiry=1, primary=refresh), "COMMITMENT_EXPIRED", "commitment_expiry")
    verdict(port_number, signed(vault, "spend", primary=bodies["spend"], escape=escape_psbt), "BAD_PIN", "pin")
    c.insist(request(port_number, "POST", "/sign", signed(vault, "refresh", primary="%%%%"))[0] == 400,
             "invalid PSBT refusal")
    nonce = secrets.token_hex(32)
    status, answer = request(port_number, "POST", "/sign", signed(vault, "refresh", nonce=nonce, primary="A"*790000))
    c.insist(status == 400 and str(c.MAX_MSG_BYTES).encode() in answer, "envelope size refusal")
    verdict(port_number, signed(vault, "refresh", nonce=nonce, primary=refresh), "NONCE_REPLAYED", "coord_nonce")


class Fake(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    tip = "11" * 32
    old = "22" * 32

    def log_message(self, *_):
        pass

    def reply(self, method, params):
        old, tip = self.old, self.tip
        state = self.server
        match method:
            case "getblockchaininfo":
                if next(getattr(state, "lost", iter(())), False):
                    raise KeyError(method)
                return dict(chain=getattr(state, "chain", "regtest"), initialblockdownload=False, blocks=101, bestblockhash=tip)
            case "getindexinfo":
                return dict(txindex=dict(synced=True))
            case "getnetworkinfo":
                return {"incrementalfee": 0}
            case "createwallet":
                if getattr(state, "disable_wallet", False):
                    raise KeyError(method)
                return {"name": params[0]}
            case "unloadwallet":
                return {}
            case "listwallets":
                if getattr(state, "disable_wallet", False):
                    raise KeyError(method)
                return []
            case "getblockhash":
                return tip if params[0] == 101 else old
            case "getblockheader":
                block = params[0]
                return dict(hash=block, confirmations=1, height=101 if block == tip else 1,
                            mediantime=state.now if block == tip else state.now-3000000)
            case "getrawtransaction":
                return dict(hex=state.parent.hex(), txid=state.txid, blockhash=old)
            case "gettxout":
                return dict(value=1, confirmations=101, scriptPubKey={"hex": state.script.hex()})
            case "gettxspendingprevout":
                return params[0]
            case _:
                state.broadcasts += method in {"sendrawtransaction", "submitpackage"}
                raise KeyError(method)

    def do_POST(self):
        request_rows = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        if hook := getattr(self.server, "on_call", None):
            hook()
        result = []
        for row in request_rows:
            self.server.last_method = row["method"]
            if row["method"] == "getwalletinfo":
                if gate := getattr(self.server, "wallet_gate", None):
                    gate.wait(20)
                self.server.wallet_checks = getattr(self.server, "wallet_checks", 0) + 1
            reply = {"jsonrpc": "2.0", "id": row["id"]}
            try:
                if row["method"] == "getrawtransaction" and row["params"][0] != self.server.txid:
                    reply["error"] = {"code": -5}
                else:
                    reply["result"] = self.reply(row["method"], row["params"])
            except KeyError:
                reply["error"] = {"code": -32601}
            result.append(reply)
        data = json.dumps(result, separators=(",", ":")).replace('"incrementalfee":0', '"incrementalfee":0.00000000')
        data = data.replace('"value":1,', '"value":1.00000000,').encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Connection", "close")
        self.end_headers()
        try:
            self.wfile.write(data)
        except BrokenPipeError:
            pass


def attach(vault, server):
    server.now = int(time())
    server.broadcasts = 0
    server.script = b"\x00\x20" + c.sha256(witness(vault))
    server.parent = tx_bytes(secrets.token_bytes(32) + le(0, 4), le(0xFFFFFFFF, 4),
                             [txout(100000000, server.script)] * 25)
    server.txid = hash256(server.parent)[::-1].hex()


@contextmanager
def backend_running(server):
    server.now, server.broadcasts = int(time()), 0
    worker = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": .05})
    worker.start()
    try:
        yield server
    finally:
        server.shutdown()
        worker.join(timeout=5)
        c.insist(not worker.is_alive(), "fake backend failed to stop")


@contextmanager
def fake(vault, server):
    attach(vault, server)
    with backend_running(server):
        yield server.txid


def installed(root, count, inventory, surfaces=False, limits=False):
    binary = root / "btc-policy-node"
    shutil.copyfile(BIN / binary.name, binary)
    binary.chmod(0o755)
    with http.server.ThreadingHTTPServer((HOST, 0), Fake) as backend, backend_running(backend), ExitStack() as nodes:
        ports = available_ports(5)
        backend.disable_wallet = surfaces
        backend.wallet_gate = threading.Event()
        auth = base64.b64encode(b"fixture:" + c.secret(inventory, 16).hex().encode()).decode()
        config = {"rpc_addr": f"{HOST}:{backend.server_port}", "auth": auth}
        vault = c.create(root, inventory, backends=[config]*5, listen_ports=ports, spawn=guardians(root, binary, inventory))
        attach(vault, backend)
        txid = backend.txid
        for member in vault.members:
            nodes.enter_context(member)
        attempt = setup.attempt()
        for i, configuration, child in list(c.startups(vault))[:count]:
            # Ingress fixtures run without a live relay quorum.
            with child:
                child.start(configuration, vault.pins, attempt)
                child.serving_line()
                expected_port = vault.configs[i][0]["listen_port"]
                health = read_surface(expected_port, "/healthz")
                c.insist(not health["vault_wallet_serving"], "the node advertised a vault wallet after only a write probe")
                backend.wallet_gate.set()
                check_health(health, False, wallet=False)
                c.insist(health["setup_attempt"] == c.tagged("btc-policy/setup-attempt/v0", bytes.fromhex(attempt)).hex(),
                         "health does not identify the accepted setup attempt")
                if limits:
                    connection_limits(expected_port)
                    return
                if surfaces:
                    c.insist(read_surface(expected_port, "/pending") == {"pending": []}, "fresh pending")
                    c.insist(read_surface(expected_port, "/events?since=0") == {"alerts": [], "cursor": 0}, "fresh events")
                else:
                    capped_refresh(expected_port, vault, txid)
                    refusal_checks(expected_port, vault, txid, 0, 100000000, refresh_signs=True)
        c.insist(backend.broadcasts == 0, "installed node attempted broadcast")


def run_worker(root, path, endpoint, mode, *extra, wrap=()):
    return Node([*wrap, BIN / "node-test", "lifecycle", path, endpoint, mode, *extra], root)


def thread_shortage(root):
    """The second and third thread that each thread of the process starts are refused at first."""
    path, endpoint = root / "threads", port()
    path.write_bytes(b"test fixture\n")
    wrap = (shutil.which("strace"), "-f", "-qq", "-o", "/dev/null", "-e", "trace=clone3",
            "-e", "inject=clone3:error=EAGAIN:when=2..3")
    with run_worker(root, path, f"{HOST}:{endpoint}", "shed", wrap=wrap) as child:
        c.insist(child.line() == b"fresh process\n" and child.line() == b"ready\n", "thread fixture readiness")
        for _ in range(3):
            c.insist(read_surface(endpoint, "/healthz")["serving"], "a refused thread ended the listener")
    path = root / "refused-start"
    path.write_bytes(b"test fixture\n")
    for name, mask in (("first.slot", 1), ("second.slot", 0)):
        (root / name).write_bytes(bytes(32) + bytes([mask]))
    with run_worker(root, path, f"{HOST}:{port()}", "refused-start", wrap=(*wrap[:-1], wrap[-1].replace("2..3", "2..50"))) as child:
        c.insist(child.line() == b"fresh process\n" and child.line() == b"deadline kept\n",
                 "the deadline stood still while a thread could not start")



def fault_checks(root, inventory):
    normal, duress = (prefix + c.secret(inventory, 16).hex().encode() for prefix in (b"1", b"9"))
    inventory.extend((normal, duress))

    def body(pin):
        return (b'{"spend":{"spend":"cHNidP8=","escape":"cHNidP8=","pin":"' + pin +
                b'","nonce":"00","expiry":1,"policy_version":1,"coord_sig":"00"}}')

    for case in ("sign", "store", "outer", "late", "shed"):
        path = root / case
        mode = case
        path.write_bytes(b"test fixture\n")
        endpoint = port()
        with run_worker(root, path, f"{HOST}:{endpoint}", mode) as child:
            c.insist(child.line() == b"fresh process\n" and child.line() == b"ready\n", "fault worker readiness")
            if mode == "shed":
                with ThreadPoolExecutor(max_workers=2) as pool:
                    accepted = [pool.submit(request, endpoint, "POST", "/sign", body(pin)) for pin in (normal, duress)]
                    c.insist(all(job.result()[0] == 408 for job in accepted), "accepted jobs did not time out")
                normal_reply = request(endpoint, "POST", "/sign", body(normal))
                duress_reply = request(endpoint, "POST", "/sign", body(duress))
                c.insist(normal_reply == duress_reply == (429, b'{"error":"sign capacity exhausted"}'),
                         "shed reply differs by PIN or permit released before job finished")
                child.process.stdin.write(b"continue\n")
                c.insist(child.line() == b"shed verdict passed\n", "shed job did not continue")
                continue
            if mode == "late":
                with socket.create_connection((HOST, endpoint), timeout=5) as client:
                    payload = body(normal)
                    header = f"POST /sign HTTP/1.1\r\nContent-Length: {len(payload)}\r\n\r\n".encode()
                    client.sendall(header + payload)
                    with client.makefile("rb") as response:
                        reply = response.read()
                    c.insist(reply.startswith(b"HTTP/1.1 408 ") and reply.count(b"HTTP/1.1 ") == 1,
                             "late fault did not yield exactly one deadline response")
                child.process.stdin.write(b"continue\n")
            else:
                c.insist(request(endpoint, "POST", "/sign", body(normal))[0] == 500, "fault HTTP status")
            child.fixture_line(b"fault verdict passed\n")
            check_health(read_surface(endpoint, "/healthz"), mode != "outer")
            pending = (200, b'{"pending":[]}') if mode == "outer" else (500, b'{"error":"pending snapshot failed"}')
            c.insist(request(endpoint, "GET", "/pending") == pending, "pending poison response")


def raw_exchange(endpoint, data):
    with socket.create_connection((HOST, endpoint), timeout=15) as client:
        with suppress(BrokenPipeError, ConnectionResetError):
            client.sendall(data)
        # The node may have refused and closed already, which resets the connection. Its reply
        # still arrives first, and every caller checks that reply.
        try:
            client.shutdown(socket.SHUT_WR)
        except OSError as error:
            if error.errno != errno.ENOTCONN:
                raise
        reply = bytearray()
        with suppress(ConnectionResetError):
            while chunk := client.recv(65536):
                reply += chunk
        return bytes(reply)


def read_bodies(exchange, large=True):
    """API-5: a read route ignores the content of a request body, answers once and closes. `exchange`
    sends the bytes and reads to the end of the connection."""
    second = b"GET /pending HTTP/1.1\r\n\r\n"
    for label, length, sent in (("announced and never sent", 5, b""), ("sent", 2, b"{}"), ("not JSON", 3, b"\xff\0x"),
                                ("another request", len(second), second), ("a pipelined request", 0, second),
                                ("over 1 MiB", 2 << 20, b"a" * (2 << 20 if large else 0))):
        head = f"GET /healthz HTTP/1.1\r\nHost: x\r\nContent-Length: {length}\r\n\r\n".encode()
        reply = exchange(head + sent)
        header, _, answer = reply.partition(b"\r\n\r\n")
        c.insist(header.startswith(b"HTTP/1.1 200 ") and reply.count(b"HTTP/1.1 ") == 1 and
                 b"\r\nConnection: close" in header and json.loads(answer)["serving"] is True,
                 f"a read with a body {label} was not answered once and closed: {reply[:200]!r}")


def connection_limits(endpoint):
    limit = 16 * 1024
    head = b"GET /healthz HTTP/1.1\r\nX-Fixture: "
    end = b"\r\n\r\n"
    data = head + b"a" * (limit - len(head) - len(end))
    c.insist(raw_exchange(endpoint, data + end).startswith(b"HTTP/1.1 200 "),
             "16 KiB header was refused")
    c.insist(raw_exchange(endpoint, data + b"a" + end).startswith(b"HTTP/1.1 400 "),
             "header larger than 16 KiB was accepted")
    c.insist(raw_exchange(endpoint, b"GET /sign HTTP/1.1\r\n").startswith(b"HTTP/1.1 405 "),
             "sign method check did not precede the remaining headers")
    c.insist(raw_exchange(endpoint, b"GET /unknown HTTP/1.1\r\n").startswith(b"HTTP/1.1 404 "),
             "route lookup did not precede the remaining headers")
    read_bodies(lambda data: raw_exchange(endpoint, data))
    # RFC 9112 5: a field line is a token, a colon directly after it and a value on that one line.
    for field in (b"X : v", b"X\t: v", b" X: v", b"\tX: v", b"X Y: v", b": v", b":", b"X", b"X: v\n", b"X: v\nY: w",
                  b"X\n: v"):
        c.insist(raw_exchange(endpoint, b"GET /healthz HTTP/1.1\r\n" + field + end).startswith(b"HTTP/1.1 400 "),
                 f"malformed header line was accepted: {field!r}")
    for field in (b"X:v", b"X: \t v w:\t", b"!#$%&'*+-.^_`|~09azAZ: v", b"X:"):
        c.insist(raw_exchange(endpoint, b"GET /healthz HTTP/1.1\r\n" + field + end).startswith(b"HTTP/1.1 200 "),
                 f"well-formed header line was refused: {field!r}")
    start = b"POST /sign HTTP/1.1\r\nContent-Length: 128\r\n"
    for label, part in (("header", start), ("body", start + b"\r\n{")):
        stalled_connections(endpoint, label, part)
    c.insist(raw_exchange(endpoint, head + b"a" + end).startswith(b"HTTP/1.1 200 "),
             "body timeout did not release the connection slots")
    print("Installed node: 128 connections, 16 KiB headers, header line grammar, five-second header and /sign body deadlines")


def stalled_connections(endpoint, label, part):
    with ExitStack() as clients:
        started = monotonic()
        waiting = [clients.enter_context(socket.create_connection((HOST, endpoint), timeout=8))
                   for _ in range(128)]
        for client in waiting:
            client.sendall(part)
        with socket.create_connection((HOST, endpoint), timeout=2) as excess:
            try:
                excess.sendall(b"GET /healthz HTTP/1.1\r\n\r\n")
                response = excess.recv(128)
            except ConnectionResetError:
                response = b""
            c.insist(not response, "connection 129 was admitted")
        for client in waiting:
            with client.makefile("rb") as stream:
                try:
                    line = stream.readline()
                except TimeoutError:
                    line = b""
                c.insist(line == b"HTTP/1.1 408 Request Timeout\r\n",
                         f"no timeout on a stalled {label}")
                c.insist(stream.read(), f"{label} timeout response was truncated")
        c.insist(4.5 <= monotonic() - started <= 8, f"timeout deadline: {label}")


def receive_heap(root, inventory):
    from heap import scan

    path = root / "receive-heap"
    path.write_bytes(b"test fixture\n")
    endpoint = port()
    first, second, unframed, overflow, header, stalled = (c.secret(inventory, 24).hex().encode() for _ in range(6))
    inventory.extend((first, second, unframed, overflow, header, stalled))
    with run_worker(root, path, f"{HOST}:{endpoint}", "shed") as child:
        c.insist(child.line() == b"fresh process\n" and child.line() == b"ready\n", "heap worker readiness")

        def clear(markers):
            found, _ = scan(child.process.pid, markers)
            c.insist(not found, f"receive allocation retained a body marker: {', '.join(sorted(found))}")

        malformed = b'{"spend":{"ignored":"' + first + b"A"*9000 + second
        c.insist(request(endpoint, "POST", "/sign", malformed)[0] == 400, "heap request was not malformed")
        # Body bytes before any header delimiter, ended by the client or by the header bound,
        # and body bytes framed as a header line, first where a name goes and then as a value.
        start = b"POST /sign HTTP/1.1\r\nContent-Length: 90\r\n"
        refusal = b"HTTP/1.1 400 "
        c.insist(raw_exchange(endpoint, start + b'{"spend":{"pin":"' + unframed + b'"}}').startswith(refusal),
                 "unframed request was not refused")
        # The next connection can reuse the buffer that held this marker.
        clear({"unframed header buffer": [unframed]})
        c.insist(raw_exchange(endpoint, start + b'{"spend":{"pin":"' + overflow + b"A"*17000).startswith(refusal),
                 "unbounded header was not refused")
        framed = b'{"spend":{"pin":"' + header + b'"}}\r\n\r\n'
        c.insist(raw_exchange(endpoint, b"GET /healthz HTTP/1.1\r\n" + framed).startswith(refusal),
                 "header-framed body was not refused")
        clear({"refused header text": [header]})
        c.insist(raw_exchange(endpoint, b"GET /healthz HTTP/1.1\r\nX: " + framed).startswith(b"HTTP/1.1 200 "),
                 "body framed as a header value was not served")
        clear({"receive buffers": [first, second], "unframed header buffer": [unframed],
               "bounded header buffer": [overflow], "header text": [header]})
        # A later body chunk arrives on its own, then the client stalls until the node gives up.
        with socket.create_connection((HOST, endpoint), timeout=8) as client:
            client.sendall(b"POST /sign HTTP/1.1\r\nContent-Length: 9000\r\n\r\n{")
            sleep(0.2)
            client.sendall(b'"spend":{"pin":"' + stalled)
            c.insist(client.recv(64).startswith(b"HTTP/1.1 408 "), "stalled body was not refused")
        clear({"stalled body": [stalled]})
    print("Receive heap scan: header buffers, header tail and later body chunks clear")


def relay_reply_heap(root, inventory):
    from heap import scan

    for valid in (True, False):
        header, first, second = (c.secret(inventory, 24).hex().encode() for _ in range(3))
        inventory.extend((header, first, second))
        body = b'{"status":"REJECTED","reason":"' + first + b"B" * 9000 + second + b'"}'
        length = len(body) + (0 if valid else 7)
        with socket.create_server((HOST, 0)) as listener:
            listener.settimeout(10)
            endpoint = f"{HOST}:{listener.getsockname()[1]}"
            with Node([BIN / "node-test", "relay-reply-heap", endpoint], root, b"", env={}) as child:
                conn, _ = listener.accept()
                with conn, conn.makefile("rb") as reader:
                    conn.settimeout(10)
                    while (line := reader.readline()) and line != b"\r\n":
                        pass
                    c.insist(line == b"\r\n" and reader.read(4) == b"e30=", "relay reply request framing")
                    reply = (b"HTTP/1.1 400 Bad Request\r\nX-Fixture: " + header +
                             b"\r\nContent-Length: " + str(length).encode() + b"\r\n\r\n")
                    conn.sendall(reply + body)
                expected = b"rejected\n" if valid else b"transport\n"
                c.insist(child.line() == expected, "relay reply classification")
                found, _ = scan(child.process.pid, {"relay echo": [header, first, second]})
                c.insist(not found, "relay reply retained an echoed marker")
    print("Relay reply heap scan: complete and truncated replies clear")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", type=int, default=1, choices=(1, 5))
    parser.add_argument("--only", choices=("installed", "surfaces", "checkpoints", "faults",
                                           "heap", "reply-heap", "connection-limits"))
    parser.add_argument("--ram-worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    # The offline fixture files are scoped to this private run.
    os.umask(0o077)
    if not args.ram_worker:
        script = Path(__file__).resolve()
        os.execvp("sh", ["sh", script.with_name("live-ram.sh"), sys.executable, "-I", script,
                         "--ram-worker", *sys.argv[1:]])
    c.insist(os.getpid() == 1, "lifecycle checks require their own PID namespace")
    inventory = []
    with c.ram_folder("policy-lifecycle-") as root, stopping_guardians():
        if args.only in (None, "installed", "surfaces", "connection-limits"):
            (root / "installed").mkdir()
            installed(root / "installed", args.count, inventory, surfaces=args.only == "surfaces",
                      limits=args.only == "connection-limits")
            if args.only in (None, "installed"):
                print(f"Installed revision-5 node: {args.count} startup(s), refusals and acceptance passed")
                (root / "surfaces").mkdir()
                installed(root / "surfaces", 1, inventory, surfaces=True)
        if args.only in (None, "checkpoints"):
            (root / "checkpoints").mkdir()
            thread_shortage(root / "checkpoints")
        if args.only in (None, "faults"):
            (root / "faults").mkdir()
            fault_checks(root / "faults", inventory)
            print("Lifecycle faults: sign, store, outer, late, shed and write-failed passed")
        if args.only in (None, "heap"):
            receive_heap(root, inventory)
        if args.only in (None, "reply-heap"):
            relay_reply_heap(root, inventory)
    print("Lifecycle: PASS")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        detail = str(exc) if isinstance(exc, (ValueError, OSError)) else type(exc).__name__
        print("lifecycle: " + detail, file=sys.stderr)
        raise SystemExit(1)
