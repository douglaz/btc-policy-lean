"""`btc-policy-operator watch` against five scripted guardians on loopback.

Each fake guardian answers `/healthz`, `/pending` and `/events` from a script with one entry per
poll, so one `watch --count N --interval 0` run sees every alert class raised and cleared in a
known order. The hook is a shell script that records its arguments and environment; values the
guardians send that a shell would expand reach it unexpanded."""

import base64
from contextlib import ExitStack
import http.server
import json
from pathlib import Path
import shlex
import shutil
import stat
import subprocess
import sys
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import kit as k
import lifecycle as l

HOSTILE = "$(touch pwned)`touch pwned`;touch pwned"
CLASSES = ("GUARDIAN_UNREACHABLE_OR_STALE", "QUORUM_LOSSES_REDUCED", "LOCKED_DOWN", "RECOVERY_PATH_SPEND",
           "CHANNEL_FRESHNESS_REJECT_BURST", "UNREQUESTED_PENDING_COMMITMENT")
ESCAPE = "AUTOMATIC_ESCAPE_UNAVAILABLE"


def sync(state, percent=None):
    return {"vault_chain_sync": {"state": state, "percent": percent, "automatic_escape_chain_ready": state == "ready"}}


def answer(health=True, locked=False, stale=False, pending=(), alerts=(), chain=sync("ready"), delay=0, submits=None,
           accepts=None):
    return {"health": health, "locked": locked, "stale": stale, "pending": pending, "alerts": list(alerts),
            "chain": chain, "delay": delay, "submits": submits, "accepts": accepts}


def recovery(txid):
    return {"kind": "RECOVERY_PATH_SPEND", "spend_txid": txid, "outpoint": f"{HOSTILE}:0", "script": "00"}


def stale(peer, count):
    return {"kind": "CHANNEL_FRESHNESS_REJECT", "peer_node_id": peer, "reject_count": count, "skew_secs": -400}


# What a stand-in does with a request beside answering it: no listener at all, or no reply.
ABSENT, LOST = object(), object()


class Guardian(http.server.BaseHTTPRequestHandler):
    """Serves a script indexed by health reads of this guardian or by a ready poll marker."""
    protocol_version = "HTTP/1.1"

    def log_message(self, *_):
        pass

    def reply(self, status, value):
        body = value.encode() if isinstance(value, str) else json.dumps(value).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        server = self.server
        if self.path == "/healthz":
            server.polls += 1
        step = server.script[min(server.poll_marker.polls, len(server.script)) - 1]
        if not step["health"]:
            return self.reply(503, {"error": "down"})
        if self.path == "/healthz":
            if step["delay"]:
                time.sleep(step["delay"])
            tick = int(time.time()) - (600 if step["stale"] else 1)
            return self.reply(200, {"serving": True, "locked_down": step["locked"], "last_deadline_tick": tick,
                                    "generation_claimed": True, "vault_wallet_serving": True, **step["chain"]})
        if self.path == "/pending":
            if step["submits"]:
                # A spend of this coordinator is sent while the poll runs.
                step["submits"].write_text("".join(f"{id}\n" for id in step["pending"]))
            if step["pending"] is None:
                return self.reply(503, {"error": "pending down"})
            return self.reply(200, {"pending": step["pending"]})
        if self.path == "/events?since=0":
            return self.reply(200, {"alerts": step["alerts"], "cursor": len(step["alerts"])})
        return self.reply(404, {"error": "unknown"})


    def do_POST(self):
        """Accepts under the id that the journal already holds or under one of its own, sends a given body or
        status and body, or hangs up."""
        self.rfile.read(int(self.headers["Content-Length"]))
        accepts = self.server.script[0]["accepts"]
        if accepts is LOST:
            self.close_connection = True
            return None
        if isinstance(accepts, tuple):
            return self.reply(*accepts)
        if isinstance(accepts, (dict, str)):
            return self.reply(200, accepts)
        self.reply(200, {"accepted": {"commitment_id": accepts.read_text().split()[-1] if accepts else "dd" * 32,
                                      "first_seen": 1, "remaining_secs": 2}})


def guardians(stack, ports, scripts, synchronized=False):
    marker = None
    for port, script in zip(ports, scripts):
        server = http.server.ThreadingHTTPServer((l.HOST, port), Guardian)
        server.script, server.polls = script, 0
        server.poll_marker = marker or server
        if synchronized:
            marker = server.poll_marker
        threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True).start()
        stack.callback(server.server_close)
        stack.callback(server.shutdown)


# Written by every hook to both of its streams. `OPR-87`: none of it reaches the watch's own.
HOOK_SPEECH = "hook-speech-on-both-streams"


def hook(folder, failing="", inherited=None):
    """A hook that appends one JSON record per call and writes `HOOK_SPEECH` to its standard
    output and error. It exits 7 for the class in `failing`."""
    script = folder / "hook.sh"
    descriptor_check = "" if inherited is None else (
        f"if [ /dev/fd/{inherited} -ef journal ]; then echo inherited > hook.inherited; fi\n")
    script.write_text("#!/bin/sh\n"
                      + descriptor_check +
                      f"printf '%s\\t%s\\t%s\\t%s\\t%s\\n' \"$1\" \"$BTC_POLICY_ALERT_CLASS\" \"$BTC_POLICY_ALERT_SUMMARY\" "
                      f"\"$2\" \"$BTC_POLICY_ALERT_JSON\" >> {folder}/hook.calls\n"
                      f"echo {HOOK_SPEECH}; echo {HOOK_SPEECH} >&2\n"
                      f"[ \"$1\" != '{failing}' ] || exit 7\n")
    script.chmod(stat.S_IRWXU)
    return script


def watch(operator, sealed, folder, *args, expect, env=None, pass_fds=()):
    result = subprocess.run([str(a) for a in (operator, "watch", "--sealed", sealed, *args)], env=env or {}, cwd=folder,
                            capture_output=True, timeout=120, pass_fds=pass_fds)
    c.insist(result.returncode == expect,
             f"watch exited {result.returncode}, not {expect}: {result.stdout.decode()[-600:]} {result.stderr.decode()[-300:]}")
    c.insist(HOOK_SPEECH.encode() not in result.stdout + result.stderr, "the hook's output reached the watch's streams")
    return result.stdout.decode()


def records(path):
    return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []


def chain_readiness(ports, operator, sealed, desk, journal):
    ready, catching, scanning = answer(), answer(chain=sync("catching_up")), answer(chain=sync("scanning", 0))

    def status(scripts, *args):
        with ExitStack() as stack:
            guardians(stack, ports, scripts)
            started = time.monotonic()
            result = subprocess.run([operator, "status", "--sealed", sealed, *args], env={}, cwd=desk,
                                    capture_output=True, timeout=65)
            return result.returncode, result.stdout.decode().splitlines(), time.monotonic() - started

    def chain(**members):
        return {"vault_chain_sync": members}

    unreported = "VAULT CHAIN SYNC NOT REPORTED"
    malformed = [sync("ready", -1), chain(state="ready", percent=None, automatic_escape_chain_ready=False),
                 chain(state="ready", automatic_escape_chain_ready=True)]
    code, lines, _ = status([[catching, ready], [scanning, ready],
                             *[[answer(stale=True, chain=value), ready] for value in malformed]])
    c.insist(code == 0 and all("vault coins at the tip" in line for line in lines[:5]) and lines[-1] == "status: ok",
             f"status missed the ready health recheck: {lines}")
    slow_scan = answer(chain=sync("scanning", 12), delay=5.5)
    pending = "ab" * 32
    code, lines, elapsed = status([[catching], [ready], [scanning, slow_scan],
                                   [catching, answer(locked=True)],
                                   [answer(chain=sync("scanning"), pending=[pending]), answer(health=False)]],
                                  "--stale-secs", "10")
    c.insist("vault coins at the tip" in lines[1] and not any("STALE" in line for line in lines),
             f"status aged a heartbeat by the recheck period: {lines}")
    c.insist(code == 3 and lines[-1] == "status: ATTENTION" and
             "STILL CATCHING UP: AUTOMATIC ESCAPE UNAVAILABLE" in lines[0] and
             "SCANNING 12%" in lines[2] and "LOCKED DOWN" in lines[3] and "UNREACHABLE" in lines[4] and
             any(line.startswith("guardians lost 1 of 5") for line in lines) and
             any(line.startswith("PENDING NOT SUBMITTED HERE") and pending in line for line in lines),
             f"status accepted persistent catching_up or counted it as a signing loss: {lines}")
    c.insist(16 <= elapsed < 27, f"status did not use one shared recheck period: {elapsed:.1f} s")
    cases = [(sync("ready"), "vault coins at the tip"), (sync("stalled", 100), "SCAN STALLED 100%"),
             (sync("never_synced"), "NEVER SYNCED"), ({}, unreported), (sync("scanning", 101), unreported)]
    code, lines, _ = status([[answer(chain=value)] for value, _ in cases])
    c.insist(code == 3 and lines[-1] == "status: ATTENTION" and
             all(label in lines[i] for i, (_, label) in enumerate(cases)), f"status chain sync: {lines}")

    log = desk / "watch-chain.jsonl"
    with ExitStack() as stack:
        guardians(stack, ports, [
            [ready],
            [answer(chain=sync("stalled", 40)), answer(chain=sync("stalled", 41)),
             answer(health=False), ready],
            [answer(chain={}), answer(chain=sync("never_synced")), ready],
            *([[ready]] * 2),
        ], synchronized=True)
        printed = watch(operator, sealed, desk, *journal, "--count", 4, "--interval", 0, "--log", log, expect=3)
    moves = [(row["key"], row["state"], row["level"]) for row in records(log) if row["class"] == ESCAPE]
    c.insist(moves == [
        ("guardian 1", "raised", "stalled"), ("guardian 2", "raised", "not reported"),
        ("guardian 2", "raised", "never_synced"), ("guardian 2", "cleared", "never_synced"),
        ("guardian 1", "cleared", "stalled"),
    ], f"watch Automatic Escape transitions differ: {moves}")
    c.insist("watch: poll 3: 4 of 5 guardians can sign, 3 alert(s) active" in printed,
             "watch dropped the Automatic Escape alert while its guardian was unreachable")


def passed_over(ports, spare, double, operator, vault, desk):
    """`OPR-49`: only an acceptance of this commitment, or a replayed nonce after a possible delivery, ends the
    offer. `API-16`: no other text of a reply is printed. The saved pair states no witness script.
    Node `double` also serves on `spare`; each case names the nodes in the order they are asked."""
    script = b"\x00\x20" + bytes(32)
    tx = l.le(2, 4) + b"\x01" + bytes(36) + b"\x00" + l.le(0xfffffffd, 4) + b"\x01" + l.txout(90_000, script) + l.le(0, 4)
    pair = base64.b64encode(b"psbt\xff" + l.psbt_map([(b"\x00", tx)]) + l.psbt_map([(b"\x01", l.txout(100_000, script))]) +
                            b"\x00").decode()
    saved, key, journal = desk / "saved.json", desk / "freeze.key", desk / "freeze-journal"
    saved.write_text(json.dumps({"spend": {"wallet_id": vault.manifest["wallet_id"], "spend": pair, "escape": pair}}))
    c.write_private(key, vault.coordinator.hex() + "\n")
    pin = vault.pins[1].decode()
    refused = lambda code: {"refusal": {"code": code, "check": pin, "detail": pin}}
    down, large, again = (503, pin), (413, {"error": pin}), refused("NONCE_REPLAYED")
    last, first = double + 1, double
    try:
        for start, answers, second, status, said in (
            (last, (down, False, journal, down, down), ABSENT, 0,
             "node {2} accepted after an unexpected HTTP status from [{0}] and another commitment id from [{1}]\n"),
            (last, (down, False, down, down, down), ABSENT, 1, " after an unexpected HTTP status from [{0}, {2}, {3}, {4}] and "
             "another commitment id from [{1}] and no answer from [{4}]; "),
            (last, ("not JSON", {"neither": pin}, refused("BAD_PIN"), refused(pin), journal), ABSENT, 0,
             "node {4} accepted after an unreadable reply from [{0}, {1}, {3}] and refusal BAD_PIN from [{2}]\n"),
            (last, (again, again, journal, down, down), ABSENT, 1,
             " after refusal NONCE_REPLAYED from [{0}, {1}]; the request may have been delivered\n"),
            # A connect that failed delivered nothing, so the replayed nonce after it is someone else's.
            (last, (ABSENT, again, journal, down, down), ABSENT, 0,
             "node {2} accepted after no answer from [{0}] and refusal NONCE_REPLAYED from [{1}]\n"),
            # One guardian's two endpoints: asked in turn, and no more once it refused.
            (first, (large, down, down, down, down), journal, 0, "node {0} accepted after HTTP 413 from [{0}]\n"),
            (first, (LOST, journal, down, down, down), again, 1,
             " after no answer from [{0}] and refusal NONCE_REPLAYED from [{0}]; the request may have been delivered\n"),
            (first, (refused("BAD_PIN"), journal, down, down, down), again, 0,
             "node {1} accepted after refusal BAD_PIN from [{0}]\n"),
        ):
            order = [(start + offset) % 5 for offset in range(5)]
            serving = [(port, [answer(accepts=how)]) for port, how in
                       (*zip((ports[node] for node in order), answers), (spare, second)) if how is not ABSENT]
            with ExitStack() as stack:
                guardians(stack, *zip(*serving))
                result = subprocess.run([str(a) for a in (operator, "freeze", "--sealed", vault.sealed, "--key", key, "--request",
                                                          saved, "--journal", journal, "--node", order[0])],
                                        input=vault.pins[1] + b"\n", env={}, cwd=desk, capture_output=True, timeout=60)
            printed = (result.stdout + result.stderr).decode()
            c.insist(result.returncode == status and said.format(*order) in printed, f"a guardian passed over: {result}")
            c.insist(pin not in printed.replace(journal.read_text().split()[-1], ""), "a guardian's text reached the output")
    finally:
        key.unlink()


def check(root, node, operator, inventory):
    *ports, spare = l.available_ports(6)
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode()}
    (root / "vault").mkdir()
    vault = k.ceremony(root / "vault", node, operator, inventory, ports=ports, backends=["127.0.0.1:8332"] * 5,
                       secrets_for=lambda _: auth, more=[f"{l.HOST}:{spare}"])
    # The stand-ins answer for the sealed guardians, and node i serves where its guardian was spawned.
    with vault:
        spawned = [guardian.spawn_index for guardian in vault.guardians]
        ports = [ports[index] for index in spawned]
    desk = root / "desk"
    desk.mkdir()
    (desk / "journal").write_text("aa" * 32 + "\n")
    ours, theirs, spent = "aa" * 32, "bb" * 32, "cc" * 32
    healthy = answer(pending=[ours])
    scripts = [
        [healthy, answer(alerts=[recovery(spent)]), answer(health=False), healthy],
        [healthy, answer(health=False), answer(health=False), healthy],
        [healthy, answer(locked=True), answer(health=False), healthy],
        [healthy, answer(pending=[ours, theirs]), answer(stale=True, pending=None), healthy],
        [healthy, answer(alerts=[stale(1, 2)]), answer(alerts=[stale(1, 5)]), answer(alerts=[stale(1, 5)])],
    ]
    log, journal = desk / "watch.jsonl", ("--journal", desk / "journal")
    with ExitStack() as stack, (desk / "journal").open() as inherited:
        guardians(stack, ports, scripts)
        printed = watch(operator, vault.sealed, desk, *journal, "--count", 4, "--interval", 0, "--log", log,
                        "--on-alert", hook(desk, failing="LOCKED_DOWN", inherited=inherited.fileno()),
                        "--burst", 3, expect=3, pass_fds=(inherited.fileno(),))
    c.insist(not (desk / "hook.inherited").exists(), "the hook inherited an open descriptor")
    lines = records(log)
    moves = [(line["class"], line["state"], line["key"], line["level"]) for line in lines]
    down, quorum, unreachable = "GUARDIAN_UNREACHABLE_OR_STALE", "QUORUM_LOSSES_REDUCED", "unreachable (HTTP 503)"
    c.insist(moves == [
        (down, "raised", "guardian 1", unreachable),
        (quorum, "raised", "federation", "1 lost"),
        ("LOCKED_DOWN", "raised", "guardian 2", "latched"),
        ("LOCKED_DOWN", "hook-failed", "guardian 2", "latched"),
        ("UNREQUESTED_PENDING_COMMITMENT", "raised", theirs, "pending"),
        ("RECOVERY_PATH_SPEND", "raised", spent, "spent"),
        (down, "raised", "guardian 0", unreachable),
        (down, "raised", "guardian 2", unreachable),
        (down, "raised", "guardian 3", "stale heartbeat"),
        (quorum, "raised", "federation", "quorum lost"),
        ("CHANNEL_FRESHNESS_REJECT_BURST", "raised", "guardian 4", "burst"),
        (down, "cleared", "guardian 0", unreachable),
        (down, "cleared", "guardian 1", unreachable),
        (down, "cleared", "guardian 2", unreachable),
        (down, "cleared", "guardian 3", "stale heartbeat"),
        (quorum, "cleared", "federation", "quorum lost"),
        ("LOCKED_DOWN", "cleared", "guardian 2", "latched"),
        ("UNREQUESTED_PENDING_COMMITMENT", "cleared", theirs, "pending"),
    ], f"watch transitions differ: {moves}. Hook outcomes: {[row['hook'] for row in lines if 'hook' in row]}")
    c.insist({line["class"] for line in lines} == set(CLASSES), "a watch alert class was never raised")
    c.insist(all(line["at"] > 0 and line["summary"] for line in lines), "a watch line lacks its time or summary")
    c.insist(lines[9]["live"] == 1 and lines[9]["threshold"] == 3 and lines[9]["guardians"] == [0, 1, 2, 3],
             f"quorum line: {lines[9]}")
    c.insist(lines[3]["hook"] == "exit 7", "the failing hook was not recorded")
    c.insist(lines[4]["guardians"] == [3] and lines[10]["rejects"] == 5, "unrequested or burst detail")
    calls = [row.split("\t") for row in (desk / "hook.calls").read_text().splitlines()]
    raised = [line for line in lines if line["state"] == "raised"]
    c.insist([call[0] for call in calls] == [line["class"] for line in raised]
             and all(call[0] == call[1] and json.loads(call[3]) == line and call[2] == line["summary"] and call[3] == call[4]
                     for call, line in zip(calls, raised)),
             "the hook was not called once per raised alert with its class, summary and line")
    c.insist(HOSTILE in calls[4][3] and not (desk / "pwned").exists(), "a guardian's text was run by a shell")
    c.insist(printed.splitlines()[-1] == "watch: ATTENTION, 10 alert(s) raised"
             and printed.count("watch: poll ") == 4, f"watch summary: {printed[-300:]}")

    # One clean poll: no line, no hook, exit 0. A guardian that answers nothing is unreachable.
    quiet = desk / "quiet.jsonl"
    with ExitStack() as stack:
        guardians(stack, ports[:4], [[healthy]] * 4)
        watch(operator, vault.sealed, desk, *journal, "--once", "--log", quiet, expect=3)
    c.insist([(line["class"], line["key"], line["level"]) for line in records(quiet)] == [
        ("GUARDIAN_UNREACHABLE_OR_STALE", "guardian 4", "unreachable"), ("QUORUM_LOSSES_REDUCED", "federation", "1 lost")],
        "a silent guardian is not unreachable")
    quiet.unlink()
    with ExitStack() as stack:
        guardians(stack, ports, [[healthy]] * 5)
        printed = watch(operator, vault.sealed, desk, *journal, "--once", "--log", quiet, "--on-alert",
                        hook(desk), expect=0)
    c.insist(printed.endswith("watch: ok\n") and quiet.read_text() == "", "a healthy poll wrote an alert")

    fresh = desk / "fresh-journal"
    for command in (("status",), ("watch", "--once")):
        fresh.unlink(missing_ok=True)
        with ExitStack() as stack:
            guardians(stack, ports, [[answer(pending=[theirs], submits=fresh)], *([[answer()]] * 4)])
            result = subprocess.run([str(a) for a in (operator, *command, "--sealed", vault.sealed, "--journal", fresh)],
                                    env={}, cwd=desk, capture_output=True, timeout=60)
        c.insist(result.returncode == 0, f"an own spend taken for a foreign one by {command[0]}: "
                 f"{result.stdout.decode()[-600:]}")

    chain_readiness(ports, operator, vault.sealed, desk, journal)
    passed_over(ports, spare, spawned.index(0), operator, vault, desk)

    slow = desk / "slow-hook.sh"
    sleep = shlex.quote(shutil.which("sleep"))
    slow.write_text("#!/bin/sh\ntrap '' TERM\nprintf '%s' \"$BTC_POLICY_TEST_MARKER\" > hook.env\n"
                    f"{sleep} 5\n: > hook.finished\n")
    slow.chmod(0o700)
    quiet.unlink()
    with ExitStack() as stack:
        guardians(stack, ports, [[answer(pending=[theirs])], *([[healthy]] * 4)])
        started = time.monotonic()
        watch(operator, vault.sealed, desk, *journal, "--once", "--log", quiet, "--on-alert", slow,
              "--hook-secs", 1, expect=3, env={"BTC_POLICY_TEST_MARKER": "inherited-marker"})
        elapsed = time.monotonic() - started
    c.insist(elapsed < 4 and (desk / "hook.env").read_text() == "" and not (desk / "hook.finished").exists()
             and records(quiet)[1]["hook"] == "killed after 1 s",
             "watch inherited the parent environment or let a timed-out hook finish")

    for args, reason in ((("--once", "--count", 2), "--once and --count exclude each other"),
                         (("--count", 0), "--count must be at least 1"),
                         (("--once", "--once"), "--once given more than once"),
                         (("--interval", "soon"), "--interval must be a whole number"),
                         (("--log", desk / "missing" / "log"), "cannot append to"),
                         (("--once", "--follow", 1), "unknown option --follow")):
        refused = subprocess.run([str(a) for a in (operator, "watch", "--sealed", vault.sealed, *args)], env={},
                                 cwd=desk, capture_output=True, timeout=60)
        c.insist(refused.returncode == 1 and reason in refused.stderr.decode() and not refused.stdout,
                 f"watch {args}: {refused}")
    c.scan_evidence(desk, inventory)
    print("watch: alert transitions, Automatic Escape readiness, hook calls, log lines and refusals: PASS")
