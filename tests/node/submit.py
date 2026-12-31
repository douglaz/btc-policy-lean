"""`spend submit`, `refresh submit` and `freeze` against scripted guardians and a scripted Bitcoin Core.

Each run submits its own signed coins, so the stand-ins tell the runs apart by the primary transaction
and many runs share one set of guardians. The namespace of live-ram.sh lets the memory scan read the
hardened program."""

import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import http.server
import json
import os
from pathlib import Path
import resource
import secrets
import signal
import subprocess
import sys
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import heap
import journey as j
import kit as k
import lifecycle as l

WARNING = ("delivery may already have happened; terminating ingress/watch is NOT proof the transaction did not/will not "
           "broadcast; the change may already be spent; NEVER reissue without an independent chain check.\n")
NO_DELIVERY = ("DEFINITE NO DELIVERY: no /sign request byte was written; the earlier pre-ingress warning does not apply to "
               "this batch\n")
# What a stand-in does with a request beside answering it: no listener at all, no reply, a foreign id,
# or an acceptance and more after it.
ABSENT, LOST, FOREIGN, ACCEPT, LONGER = object(), object(), object(), object(), object()
NULL, ERROR = object(), object()
# The shortest watch of a run that must end by its deadline: a loaded machine still reaches every guardian in it.
TTL, GRACE = 6, 1
# The templates of these guardians state no combine slack, so it is the default of 180 seconds.
SHORT = (f"warning: --watch-grace-secs {GRACE} is below 240, the longest combine_slack_secs of the sealed templates (180) and "
         "the 60 s between two polls: the watch can end before a late broadcast\n")


class Run:
    """One submitting command, what the guardians received from it and what Bitcoin Core tells it."""

    def __init__(self, desk, name, primary, polls, answers=None):
        self.folder = desk.folder / name
        self.folder.mkdir()
        self.desk, self.primary, self.polls, self.answers = desk, primary, polls, answers or {}
        self.journal, self.errors = self.folder / "journal", self.folder / "stderr"
        self.posts, self.polled, self.on_post, self.on_poll = [], 0, None, None
        self.status = self.out = self.err = None

    def start(self, *command, key=None, core=None, auth=None, stderr=None, before=None):
        for primary in self.primary if isinstance(self.primary, list) else [self.primary]:
            self.desk.runs[primary] = self
        self.core = http.server.ThreadingHTTPServer((l.HOST, 0), Core)
        self.core.run = self
        threading.Thread(target=self.core.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True).start()
        with self.errors.open("wb") as errors:
            self.child = subprocess.Popen(
                [str(a) for a in (self.desk.operator, *command, "--sealed", self.desk.vault.sealed, "--key",
                                  key or self.desk.key, "--core", core or f"{l.HOST}:{self.core.server_port}",
                                  "--core-auth", auth or self.desk.auth, "--journal", self.journal)],
                env={}, cwd=self.folder, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr or errors,
                preexec_fn=before)
        return self

    def end(self, typed=b""):
        try:
            self.out = self.child.communicate(typed, timeout=100)[0].decode()
        finally:
            self.child.kill()
            self.core.shutdown()
            self.core.server_close()
        self.status, self.err = self.child.returncode, self.errors.read_text()
        return self

    def entries(self):
        return [json.loads(line) for line in self.journal.read_text().splitlines()] if self.journal.exists() else []

    def __str__(self):
        return f"exit {self.status}, {len(self.posts)} requests, {self.polled} polls: {self.out} {self.err}"


class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *_):
        pass

    def body(self):
        return json.loads(self.rfile.read(int(self.headers["Content-Length"])))

    def reply(self, status, value):
        body = value.encode() if isinstance(value, str) else json.dumps(value).encode()
        self.send_response(status)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(body)


class Guardian(Handler):
    def do_POST(self):
        body = next(iter(self.body().values()))
        run = self.server.runs[body.get("spend") or body["refresh"]]
        run.posts.append({"port": self.server.server_port, "body": body, "journal": run.entries(),
                          "stderr": run.errors.read_text()})
        if run.on_post:
            run.on_post()
        answer = run.answers.get(self.server.server_port, ACCEPT)
        if answer is LOST:
            self.close_connection = True
        elif answer in (ACCEPT, FOREIGN, LONGER):
            self.reply(200, {"accepted": {
                "commitment_id": run.entries()[-1]["commitment_id"] if answer is not FOREIGN and run.entries() else "dd" * 32,
                "first_seen": 1, "remaining_secs": 2}})
            if answer is LONGER:
                time.sleep(0.3)
                self.wfile.write(b" ")
        else:
            self.reply(*(answer if isinstance(answer, tuple) else (200, answer)))


class Core(Handler):
    """Answers `gettxout` from the run's list, one entry a poll and the last one from then on."""

    def do_POST(self):
        run, (row,) = self.server.run, self.body()
        run.asked = (row["method"], row["params"])
        step = run.polls[min(run.polled, len(run.polls) - 1)]
        run.polled += 1
        if run.on_poll:
            run.on_poll()
        if step is ERROR:
            return self.reply(200, [{"jsonrpc": "2.0", "id": row["id"], "error": {"code": -28, "message": "warming up"}}])
        result = "null" if step is NULL else (
            f'{{"value":{step[0] // j.COIN}.{step[0] % j.COIN:08d},"confirmations":0,"scriptPubKey":{{"hex":"{step[1].hex()}"}}}}')
        return self.reply(200, f'[{{"jsonrpc":"2.0","id":{json.dumps(row["id"])},"result":{result}}}]')


class Desk:
    def __init__(self, root, operator, vault, ports, spare, inventory):
        self.folder, self.operator, self.vault, self.ports, self.spare = root / "desk", operator, vault, ports, spare
        self.folder.mkdir()
        self.runs, self.key, self.auth = {}, self.folder / "coordinator.key", self.folder / "core.auth"
        c.write_private(self.key, vault.coordinator.hex() + "\n")
        c.write_private(self.auth, "fixture:" + c.secret(inventory, 16).hex() + "\n")
        self.normal, self.duress = vault.pins
        self.script = j.vault_script(vault)

    def serving(self, stack, ports):
        for port in ports:
            server = http.server.ThreadingHTTPServer((l.HOST, port), Guardian)
            server.runs = self.runs
            threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True).start()
            stack.callback(server.server_close)
            stack.callback(server.shutdown)

    def spend(self, name, polls=None, *, answers=None, extra=(), ttl=TTL, grace=GRACE, **options):
        """A Spend of a coin of its own. Bitcoin Core shows its change at once unless `polls` says otherwise."""
        coin = (secrets.token_hex(32), 7, j.COIN)
        pair, hot, escape = j.pair(self.vault, coin, 1_000_000, 10_000)
        self.change = (j.COIN - 1_005_000, self.script)
        run = Run(self, name, pair["primary"], polls or [self.change], answers)
        run.pair, run.txids, run.coin = pair, [hot, escape], coin
        for part, text in (("hot", pair["primary"]), ("escape", pair["escape"])):
            (run.folder / part).write_text(text + "\n")
        return run.start("spend", "submit", "--hot", run.folder / "hot", "--escape", run.folder / "escape", "--valid-secs", ttl,
                         "--watch-grace-secs", grace, *extra, **options)

    def freeze(self, name, saved, primary, *, polls=None, answers=None, extra=(), **options):
        run = Run(self, name, primary, polls or [(j.COIN - 1_005_000, self.script)], answers)
        return run.start("freeze", "--request", saved, "--watch-grace-secs", GRACE, *extra, **options)

    def typed(self, pin=None):
        return b"SPEND\n" + (pin or self.normal) + b"\n"


def observed(desk):
    """Exit 0 needs the exact output. The record, the prompts and the warning are complete before the first byte."""
    change = j.COIN - 1_005_000
    saved = desk.folder / "saved.json"
    run = desk.spend("observed", [(change - 1, desk.script), (change, desk.script)], extra=("--save", saved)).end(desk.typed())
    post = run.posts[0]
    c.insist(len(post["journal"]) == 1, "the record was not written before the first request byte")
    c.insist(run.status == 0 and run.polled == 2 and "observed: " in run.out, f"a mismatched output ended the watch: {run}")
    c.insist(run.asked == ("gettxout", [run.txids[0], 1, True]), f"the watch asked for another output: {run.asked}")
    c.insist(post["stderr"] == SHORT + "Type SPEND to authorize:PIN: \n" + WARNING,
             f"the warning was not complete before the first request byte: {post['stderr']!r}")
    txid, vout, _ = run.coin
    entry, = post["journal"]
    c.insist(set(entry) == {"v", "commitment_id", "txids", "display", "time", "outpoints_v1"} and entry["v"] == 1
             and entry["txids"] == run.txids and entry["display"] and run.out.startswith(entry["display"])
             and entry["outpoints_v1"] == [(bytes.fromhex(txid)[::-1] + l.le(vout, 4)).hex()]
             and entry["time"] + TTL == post["body"]["expiry"],
             f"the record is not complete: {entry}")
    kept = json.loads(saved.read_text())
    c.insist(kept["expiry"] == post["body"]["expiry"] and saved.stat().st_mode & 0o077 == 0
             and (kept["spend"]["spend"], kept["spend"]["escape"]) == (run.pair["primary"], run.pair["escape"]),
             "the saved request is not the one that was sent")
    c.insist(run.err.count(WARNING) == 2 and not any(
        text in run.err for text in (*run.txids, txid, entry["outpoints_v1"][0], desk.normal.decode())),
        f"standard error: {run.err}")
    again = desk.spend("save-again", extra=("--save", saved), grace=240).end(desk.typed())
    c.insist("warning: " not in again.err, f"a grace that is long enough was called short: {again}")
    c.insist(again.status == 1 and not again.posts and json.loads(saved.read_text()) == kept, f"a saved request was replaced: {again}")


def unobserved(desk):
    change = j.COIN - 1_005_000
    run = desk.spend("inconclusive", [ERROR, (change, b"\x00\x20" + bytes(32))]).end(desk.typed())
    c.insist(run.status == 1 and run.polled == 2 and "inconclusive: " in run.err and run.err.count(WARNING) == 3
             and run.err.endswith(WARNING) and "observed" not in run.out, f"an inconclusive watch: {run}")


def refused(desk):
    answer = {"refusal": {"code": "BAD_PIN", "check": "pin", "detail": ""}}
    run = desk.spend("refused", [NULL], answers=dict.fromkeys((*desk.ports, desk.spare), answer)).end(desk.typed())
    c.insist(run.status == 1 and run.polled == 2 and len(run.posts) == 5 and "refused: " in run.err
             and run.err.count(WARNING) == 3 and NO_DELIVERY not in run.err, f"a request every guardian refused: {run}")


def lost_streams(desk):
    """Nothing is sent when the warning cannot be written. After a delivery the watch still ends its polls,
    and the lost report is an exit 1."""
    limit = 1 << 20

    def full():
        """Standard error is a file with room for the first warning and the two prompts alone."""
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))

    prompts = SHORT + "Type SPEND to authorize:PIN: \n"
    with (desk.folder / "full").open("ab") as errors:
        errors.write(bytes(limit - len(prompts)))
        errors.flush()
        run = desk.spend("warning-unwritten", stderr=errors, before=full).end(desk.typed())
    c.insist((desk.folder / "full").read_bytes().endswith(prompts.encode()) and len(run.entries()) == 1,
             "the run did not end at its warning")
    c.insist(run.status == 1 and not run.posts and not run.polled, f"a request went out without its warning: {run}")

    read, write = os.pipe()
    run = desk.spend("report-unwritten", [NULL, (j.COIN - 1_005_000, desk.script)], stderr=write)
    os.close(write)
    run.on_post = lambda: os.close(read)
    run.end(desk.typed())
    c.insist(run.status == 1 and run.polled == 2 and "observed: " in run.out, f"a lost report ended the watch: {run}")


def unconfirmed(desk):
    """The credential is not there, so a run that opened it would name it."""
    for index, typed in enumerate((b"spend\n", b"SPEND", b"SPEND \n", b"SPEND\r\n", b"\n", b"")):
        run = desk.spend(f"unconfirmed-{index}", key=desk.folder / "missing").end(typed if typed == b"SPEND" else typed + desk.normal + b"\n")
        c.insist(run.status == 1 and "not confirmed: nothing was sent" in run.err and not run.posts and not run.journal.exists(),
                 f"a spend went on without its exact confirmation: {run}")


def mistyped(desk):
    """A PIN that is no PIN sends nothing and leaves no file, so the same command runs again."""
    saved = desk.folder / "mistyped.json"
    for index, pin in enumerate((b"7" * 64, b"", b"\xff")):
        run = desk.spend(f"mistyped-{index}", extra=("--save", saved)).end(desk.typed(pin + b"\n" + desk.normal))
        c.insist(run.status == 1 and "refused: the PIN must be" in run.err and not run.posts and not saved.exists(),
                 f"a mistyped PIN left its saved request: {run}")


def refused_early(desk):
    """Each is refused before the confirmation and with no credential to open."""
    missing = desk.folder / "missing"
    for name, extra, core, status, reason in (
            ("no-ttl", {"ttl": 0}, None, 2, "--valid-secs must be at least 1"),
            ("no-grace", {"grace": 0}, None, 2, "--watch-grace-secs must be at least 1"),
            ("far", {"ttl": 2 ** 64 - 1}, None, 2, "are too large"),
            ("no-cookie", {"auth": missing}, None, 1, "cannot read"),
            ("remote", {}, "192.0.2.1:8332", 2, "--core must be 127.0.0.1:PORT")):
        run = desk.spend(name, key=missing, core=core, **extra).end()
        c.insist(run.status == status and reason in run.err and not run.out, f"{name}: {run}")
    # `OPR-16` and `OPR-17`: the cookie file itself, owner-only and of at most 4096 bytes, in one line of text.
    cookie = b"fixture:" + b"a" * 4088
    for name, make, reason in (
            ("link", lambda path: path.symlink_to(desk.auth), "is a symbolic link"),
            ("pipe", os.mkfifo, "is not a regular file"),
            ("shared", lambda path: (path.write_bytes(cookie), path.chmod(0o640)), "is not owner-only"),
            ("large", lambda path: c.write_private(path, (cookie + b"a").decode()), "holds more than 4096 bytes"),
            ("binary", lambda path: (path.touch(0o600), path.write_bytes(b"fixture:\xff")), "one line of UTF-8 text"),
            ("two-lines", lambda path: c.write_private(path, "fixture:a\nfixture:b"), "one line of UTF-8 text"),
            ("whole", lambda path: c.write_private(path, cookie.decode()), "no_such_key")):
        make(path := desk.folder / f"{name}.cookie")
        run = desk.spend(f"cookie-{name}", auth=path, key=desk.folder / "no_such_key", polls=[NULL]).end(desk.typed())
        path.unlink()
        c.insist(run.status == 1 and reason in run.err and (name == "whole" or str(path) in run.err)
                 and not run.posts and "aaaa" not in run.err, f"a cookie file was not judged as opened: {name}: {run}")
    run = desk.spend("no-such-node", key=missing, extra=("--node", 5)).end()
    c.insist(run.status == 1 and "--node 5 is no guardian of this vault" in run.err and not run.out,
             f"a guardian past the last one was taken: {run}")
    coin = (secrets.token_hex(32), 0, j.COIN)
    good, _, _ = j.pair(desk.vault, coin, 1_000_000, 10_000)
    whole, _ = j.psbt(desk.vault, [coin], [l.txout(49_000_000, j.wpkh(desk.vault.destinations[1])),
                                          l.txout(50_990_000, j.wpkh(desk.vault.destinations[1]))])
    signature = b"\x22\x02" + c.public(desk.vault.user)
    raw = base64.b64decode(good["primary"])
    at = raw.index(signature) + len(signature) + 10
    forged = base64.b64encode(raw[:at] + bytes([raw[at] ^ 1]) + raw[at + 1:]).decode()
    for name, primary, reason in (("change-elsewhere", whole, "refused: "), ("forged-signature", forged, "signature"),
                                  ("foreign-parent", with_parent(good["primary"], l.tx_bytes(bytes(36), b"\xff" * 4, [
                                      l.txout(j.COIN, desk.script)])), "stage-2:spend:non-witness-utxo")):
        run = Run(desk, name, primary, [NULL])
        (run.folder / "hot").write_text(primary)
        (run.folder / "escape").write_text(good["escape"])
        run.start("spend", "submit", "--hot", run.folder / "hot", "--escape", run.folder / "escape", "--valid-secs", TTL,
                  "--watch-grace-secs", GRACE, key=missing).end(desk.typed())
        c.insist(run.status == 1 and reason in run.err and "Type SPEND" not in run.err and not run.posts, f"{name}: {run}")


def with_parent(text, parent):
    """The packet with a full parent in its input map, as an external signer may leave it."""
    raw = base64.b64decode(text)
    at = raw.index(b"\x01\x01\x2b")
    return base64.b64encode(raw[:at] + b"\x01\x00" + l.blob(parent) + raw[at:]).decode()


def parents(desk):
    """A signer's own full parent is checked and goes no further, and neither do OPR-94's fields, which are
    not compared with anything: the request is the one the same signatures give without them."""
    parent = l.tx_bytes(secrets.token_bytes(32) + l.le(0, 4), b"\xff" * 4, [l.txout(j.COIN, desk.script)])
    coin = (l.hash256(parent)[::-1].hex(), 0, j.COIN)
    pair, _, _ = j.pair(desk.vault, coin, 1_000_000, 10_000)
    run = Run(desk, "parents", pair["primary"], [(j.COIN - 1_005_000, desk.script)])
    hints = {c.public(desk.vault.user): bytes(12), c.public(desk.vault.recovery[0]): b"\7" * 8}
    for part, text, marked in (("hot", pair["primary"], (0, 1)), ("escape", pair["escape"], ())):
        (run.folder / part).write_text(j.with_hints(with_parent(text, parent), hints, *marked))
    run.start("spend", "submit", "--hot", run.folder / "hot", "--escape", run.folder / "escape", "--valid-secs", TTL,
              "--watch-grace-secs", GRACE).end(desk.typed())
    # The stand-in guardians take no other request than the bare one, so one with the fields leaves no post.
    sent = run.posts[0]["body"] if run.posts else {}
    c.insist(run.status == 0 and (sent.get("spend"), sent.get("escape")) == (pair["primary"], pair["escape"]),
             f"a field that only a signer needs was sent on: {run}")


def frozen(desk):
    """`OPR-90`: the saved pair and expiry with a fresh nonce, and the same output under either PIN."""
    saved = desk.folder / "freeze.json"
    first = desk.spend("frozen", ttl=600, extra=("--save", saved)).end(desk.typed())
    seen = []
    for name, pin in (("normal", desk.normal), ("duress", desk.duress)):
        run = desk.freeze(name, saved, first.primary).end(desk.typed(pin))
        c.insist(run.status == 0, f"freeze under the {name} PIN: {run}")
        body, sent = run.posts[0]["body"], first.posts[0]["body"]
        c.insist(body["expiry"] == sent["expiry"] and body["nonce"] != sent["nonce"] and body["pin"] == pin.decode()
                 and run.entries()[0]["commitment_id"] == first.entries()[0]["commitment_id"],
                 f"freeze did not send the saved request again: {run}")
        seen.append((run.status, run.out, run.err))
    c.insist(seen[0] == seen[1], f"the output tells the PINs apart: {seen}")
    # Bitcoin Core deletes its cookie when it stops, and writes one when it starts.
    cookie = desk.folder / "cookie"
    run = desk.freeze("no-cookie-yet", saved, first.primary, auth=cookie)
    run.on_post = lambda: c.write_private(cookie, desk.auth.read_text())
    run.end(desk.typed(desk.duress))
    cookie.unlink(missing_ok=True)
    c.insist(run.status == 0 and len(run.posts) == 1, f"a freeze waited for Bitcoin Core's cookie: {run}")
    kept = json.loads(saved.read_text())
    for name, text in (("expired", json.dumps(kept | {"expiry": int(time.time()) - 1})),
                       ("no-expiry", json.dumps(kept | {"expiry": None})), ("half-written", json.dumps(kept)[:-20])):
        saved.write_text(text)
        run = desk.freeze(name, saved, first.primary).end(desk.typed())
        c.insist(run.status == 1 and "through spend submit" in run.err and not run.posts, f"freeze of an {name} request: {run}")


def batches(desk):
    """`OPR-65`: the next batch goes out only after the one before it was observed."""
    def submit(name, *polls):
        coins = [(secrets.token_hex(32), 0, value) for value in (60_000_000, 70_000_000)]
        packets = [j.psbt(desk.vault, [coin], [l.txout(coin[2] - 5000, desk.script)])[0] for coin in coins]
        run = Run(desk, name, packets, [polls[0], (69_995_000, desk.script)])
        for index, packet in enumerate(packets):
            (run.folder / str(index)).write_text(j.with_hints(packet, {c.public(desk.vault.user): bytes(12)}, 0))
        return run.start("refresh", "submit", "--psbt", run.folder / "0", "--psbt", run.folder / "1", "--valid-secs", TTL,
                         "--watch-grace-secs", GRACE).end()

    run = submit("batches", (59_995_000, desk.script))
    c.insist(run.status == 0 and len(run.posts) == 2 and "batch 2 of 2: observed" in run.out
             and all("outpoints_v1" not in entry for entry in run.entries()), f"two observed batches: {run}")
    run = submit("batch-unobserved", NULL)
    c.insist(run.status == 1 and len(run.posts) == 1 and "batch 1 of 2: inconclusive" in run.err
             and "batch 2 of 2: unsent" in run.err, f"a batch went out after one that was not observed: {run}")


def wiped(desk):
    """The PIN, the credential and the request are gone from the program's memory before the watch."""
    run = desk.spend("wiped", [NULL, (j.COIN - 1_005_000, desk.script)])
    found = []

    def scan():
        """Bitcoin Core can have the request before the program wipes its copy, so a finding must last."""
        end = time.monotonic() + 3
        while not found or found[0] != {"journal path"} and time.monotonic() < end:
            found[:] = [heap.scan(run.child.pid, {
                "PIN": [desk.normal, heap.boxed(desk.normal)],
                "coordinator key": [desk.vault.coordinator, desk.vault.coordinator.hex().encode()],
                "cookie": [desk.auth.read_bytes().strip().split(b":")[1], base64.b64encode(desk.auth.read_bytes().strip())],
                "journal path": [str(run.journal).encode()]})[0]]

    run.on_poll = lambda: found or scan()
    run.end(desk.typed())
    c.insist(run.status == 0 and found == [{"journal path"}], f"secrets in memory during the watch: {found}")


def passed_over(desk, double):
    """`OPR-49`: only an acceptance of this commitment, or a replayed nonce after a possible delivery, ends the
    offer. `API-16`: no other text of a reply is printed. Node `double` also serves on the spare port; each
    case names the nodes in the order they are asked."""
    saved, pin = desk.folder / "passed.json", desk.duress.decode()
    pair, _, _ = j.pair(desk.vault, (secrets.token_hex(32), 0, j.COIN), 1_000_000, 10_000)
    saved.write_text(json.dumps({"spend": {"wallet_id": desk.vault.manifest["wallet_id"], "spend": pair["primary"],
                                           "escape": pair["escape"]}, "expiry": int(time.time()) + 3600}))
    code = lambda text: {"refusal": {"code": text, "check": pin, "detail": pin}}
    down, large, again = (503, pin), (413, {"error": pin}), code("NONCE_REPLAYED")
    last, first = double + 1, double
    for index, (start, answers, second, said) in enumerate((
        (last, (down, FOREIGN, ACCEPT, down, down), ABSENT,
         "node {2} accepted after an unexpected HTTP status from [{0}] and another commitment id from [{1}]\n"),
        (last, (down, FOREIGN, down, down, down), ABSENT, " after an unexpected HTTP status from [{0}, {2}, {3}, {4}] and "
         "another commitment id from [{1}] and no answer from [{4}]; "),
        (last, ("not JSON", {"neither": pin}, code("BAD_PIN"), code(pin), ACCEPT), ABSENT,
         "node {4} accepted after an unreadable reply from [{0}, {1}, {3}] and refusal BAD_PIN from [{2}]\n"),
        (last, (again, again, ACCEPT, down, down), ABSENT,
         " after refusal NONCE_REPLAYED from [{0}, {1}]; the request may have been delivered\n"),
        # `OPR-50`: a reply to /sign is complete only at the end of its stream.
        (last, (LONGER, ACCEPT, down, down, down), ABSENT, "node {1} accepted after no answer from [{0}]\n"),
        # A connect that failed delivered nothing, so the replayed nonce after it is someone else's.
        (last, (ABSENT, again, ACCEPT, down, down), ABSENT,
         "node {2} accepted after no answer from [{0}] and refusal NONCE_REPLAYED from [{1}]\n"),
        # One guardian's two endpoints: asked in turn, and no more once it refused.
        (first, (large, down, down, down, down), ACCEPT, "node {0} accepted after HTTP 413 from [{0}]\n"),
        (first, (LOST, ACCEPT, down, down, down), again,
         " after no answer from [{0}] and refusal NONCE_REPLAYED from [{0}]; the request may have been delivered\n"),
        (first, (code("BAD_PIN"), ACCEPT, down, down, down), again, "node {1} accepted after refusal BAD_PIN from [{0}]\n"),
    )):
        order = [(start + offset) % 5 for offset in range(5)]
        serving = {port: how for port, how in (*zip((desk.ports[node] for node in order), answers), (desk.spare, second))
                   if how is not ABSENT}
        with ExitStack() as stack:
            desk.serving(stack, serving)
            run = desk.freeze(f"passed-{index}", saved, pair["primary"], answers=serving,
                              extra=("--node", order[0])).end(desk.typed(desk.duress))
        c.insist(run.status == 0 and said.format(*order) in run.err, f"a guardian passed over: {run}")
        c.insist(pin not in run.out + run.err, "a guardian's text reached the output")


def undelivered(desk):
    saved = desk.folder / "undelivered.json"
    run = desk.spend("undelivered", [NULL], ttl=600, extra=("--save", saved)).end(desk.typed())
    c.insist(run.status == 1 and not run.polled and len(run.entries()) == 1 and run.err.count(WARNING) == 1
             and NO_DELIVERY + "no-delivery" in run.err, f"a request no guardian could receive: {run}")
    run = desk.freeze("undelivered-freeze", saved, run.primary, polls=[NULL]).end(desk.typed(desk.duress))
    c.insist(run.status == 1 and NO_DELIVERY + "no-delivery" in run.err and "Nothing was frozen: the saved spend may still be "
             "pending" in run.err, f"a freeze no guardian could receive: {run}")


CASES = (observed, unobserved, refused, lost_streams, unconfirmed, mistyped, refused_early, parents, frozen, batches, wiped)


def check(bindir, only):
    inventory = []
    with c.ram_folder("policy-submit-") as root, l.stopping_guardians():
        operator = bindir / "btc-policy-operator"
        *ports, spare = l.available_ports(6)
        auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode()}
        (root / "vault").mkdir()
        vault = k.ceremony(root / "vault", bindir / "btc-policy-node", operator, inventory, ports=ports,
                           backends=["127.0.0.1:8332"] * 5, secrets_for=lambda _: auth, more=[f"{l.HOST}:{spare}"])
        # The stand-ins answer for the sealed guardians, and node i serves where its guardian was spawned.
        with vault:
            spawned = [guardian.spawn_index for guardian in vault.guardians]
        desk = Desk(root, operator, vault, [ports[index] for index in spawned], spare, inventory)
        # `OPR-10`: a damaged wallet policy file stops no submission and no freeze.
        (vault.sealed / "wallet-policy.json").write_text("{}")
        chosen = [case for case in CASES if only in (None, case.__name__)]
        with ExitStack() as stack, ThreadPoolExecutor(max_workers=6) as pool:
            desk.serving(stack, [*desk.ports, spare])
            for done in [pool.submit(case, desk) for case in chosen]:
                done.result()
        # These need some guardian's port closed.
        if only in (None, "undelivered"):
            undelivered(desk)
        if only in (None, "passed_over"):
            passed_over(desk, spawned.index(0))
        desk.key.unlink()
        desk.auth.unlink()
        c.scan_evidence(desk.folder, inventory)
    print("submit: outcomes, record, prompts, saved requests, batches and wiping: PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bindir", type=Path)
    parser.add_argument("--only", choices=[case.__name__ for case in (*CASES, undelivered, passed_over)])
    args = parser.parse_args()
    os.umask(0o077)
    script = Path(__file__).resolve()
    if os.getpid() != 1:
        os.execvp("sh", ["sh", script.with_name("live-ram.sh"), sys.executable, "-I", script, args.bindir.resolve(),
                         *(("--only", args.only) if args.only else ())])
    try:
        check(args.bindir, args.only)
    except (ValueError, subprocess.SubprocessError, OSError) as error:
        print(f"submit: {error}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
