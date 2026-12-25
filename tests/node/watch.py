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


def sync(state, percent=None):
    return {"vault_chain_sync": {"state": state, "percent": percent, "automatic_escape_chain_ready": state == "ready"}}


def answer(health=True, locked=False, stale=False, pending=(), alerts=(), chain=sync("ready")):
    return {"health": health, "locked": locked, "stale": stale, "pending": pending, "alerts": list(alerts),
            "chain": chain}


def recovery(txid):
    return {"kind": "RECOVERY_PATH_SPEND", "spend_txid": txid, "outpoint": f"{HOSTILE}:0", "script": "00"}


def stale(peer, count):
    return {"kind": "CHANNEL_FRESHNESS_REJECT", "peer_node_id": peer, "reject_count": count, "skew_secs": -400}


class Guardian(http.server.BaseHTTPRequestHandler):
    """Serves entry `polls` of its script; each `/healthz` read starts the next poll."""
    protocol_version = "HTTP/1.1"

    def log_message(self, *_):
        pass

    def reply(self, status, value):
        body = json.dumps(value).encode()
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
        step = server.script[min(server.polls, len(server.script)) - 1]
        if not step["health"]:
            return self.reply(503, {"error": "down"})
        if self.path == "/healthz":
            tick = int(time.time()) - (600 if step["stale"] else 1)
            return self.reply(200, {"serving": True, "locked_down": step["locked"], "last_deadline_tick": tick,
                                    "generation_claimed": True, "vault_wallet_serving": True, **step["chain"]})
        if self.path == "/pending":
            if step["pending"] is None:
                return self.reply(503, {"error": "pending down"})
            return self.reply(200, {"pending": step["pending"]})
        if self.path == "/events?since=0":
            return self.reply(200, {"alerts": step["alerts"], "cursor": len(step["alerts"])})
        return self.reply(404, {"error": "unknown"})


def guardians(stack, ports, scripts):
    for port, script in zip(ports, scripts):
        server = http.server.ThreadingHTTPServer((l.HOST, port), Guardian)
        server.script, server.polls = script, 0
        threading.Thread(target=server.serve_forever, daemon=True).start()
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


def check(root, node, operator, inventory):
    ports = l.available_ports(5)
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode()}
    (root / "vault").mkdir()
    vault = k.ceremony(root / "vault", node, operator, inventory, ports=ports, backends=["127.0.0.1:8332"] * 5,
                       secrets_for=lambda _: auth)
    # The stand-ins answer for the sealed guardians, and node i serves where its guardian was spawned.
    with vault:
        ports = [ports[guardian.spawn_index] for guardian in vault.guardians]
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

    # `status` says for each guardian whether its Automatic Escape has the vault's coins.
    states = ((sync("ready"), "vault coins at the tip"), (sync("catching_up"), "vault coins catching up"),
              (sync("scanning", 40), "SCANNING 40%: AUTOMATIC ESCAPE UNAVAILABLE"),
              (sync("stalled"), "SCAN STALLED: AUTOMATIC ESCAPE UNAVAILABLE"), ({}, "VAULT CHAIN SYNC NOT SERVED"))
    for chosen, calm in ((states, False), (states[:2] + states[:2] + states[:1], True)):
        with ExitStack() as stack:
            guardians(stack, ports, [[answer(chain=chain)] for chain, _ in chosen])
            shown = subprocess.run([operator, "status", "--sealed", vault.sealed], env={}, cwd=desk, capture_output=True,
                                   timeout=60)
        lines = shown.stdout.decode().splitlines()
        c.insist(all(text in line for (_, text), line in zip(chosen, lines)) and
                 lines[-1] == ("status: ok" if calm else "status: ATTENTION"), f"status chain sync: {lines}")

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
    print("watch: six alert classes raised and cleared, hook calls, log lines and refusals: PASS")
