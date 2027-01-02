"""`btc-policy-operator watch` against five scripted guardians on loopback.

Each fake guardian answers `/healthz`, `/pending` and `/events` from a script with one entry per
poll, which it knows by the polls that the watch has told of, so one `watch --count N --interval 0` run sees every alert class raised and cleared in a
known order. The hook is a shell script that records its arguments and environment. Nothing the
guardians choose, text, id or number, reaches it, the log or the output."""

import base64
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, suppress
import hashlib
import http.server
import json
from pathlib import Path
import re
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
HISTORY = "HISTORY_NEARLY_FULL"
LINK = "PEER_DELIVERY_FAILING"
# A guardian can write a short PIN with the length of a list or the age of a heartbeat.
PIN = 4821
CROWD = [hashlib.sha256(str(index).encode()).hexdigest() for index in range(PIN)]


def sync(state, percent=None):
    return {"vault_chain_sync": {"state": state, "percent": percent, "automatic_escape_chain_ready": state == "ready"}}


def answer(health=True, locked=False, age=1, pending=(), alerts=(), chain=sync("ready"), delay=0, submits=None, cursor=None,
           busy=0, history=0):
    return {"health": health, "locked": locked, "age": age, "pending": pending, "alerts": alerts,
            "chain": chain, "delay": delay, "submits": submits, "cursor": cursor, "busy": busy, "history": history}


def recovery(txid, kind="RECOVERY_PATH_SPEND"):
    return {"kind": kind, "spend_txid": txid, "outpoint": f"{txid}:0", "script": "00"}


def stale(peer, count, skew=-400):
    return {"kind": "CHANNEL_FRESHNESS_REJECT", "peer_node_id": peer, "reject_count": count, "skew_secs": skew}



class Guardian(http.server.BaseHTTPRequestHandler):
    """Serves a script indexed by the polls of a watch. Another command polls once: then each read of `/healthz`
    takes the next entry, and the other reads the first. An entry without `health` answers nothing but errors, and one
    whose `health` is None answers the other reads."""
    protocol_version = "HTTP/1.1"
    # The last credential that each port was given, and where the watch over it writes its lines.
    credentials, screens = {}, {}

    def log_message(self, *_):
        pass

    def reply(self, status, value):
        body = value.encode() if isinstance(value, str) else json.dumps(value).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        # A reader that has waited long enough is gone.
        with suppress(ConnectionError):
            self.end_headers()
            self.wfile.write(body)

    def do_GET(self):
        server = self.server
        self.credentials[server.server_port] = self.headers.get("Authorization")
        screen, number = self.screens[server.server_port], 0
        if screen.exists():
            number = screen.read_bytes().count(b"watch: poll ")
        elif self.path == "/healthz":
            number = server.healths = server.healths + 1
        step = server.script[min(number, len(server.script) - 1)]
        time.sleep(step["delay"])
        if step["health"] is False or step["health"] is None and self.path == "/healthz":
            return self.reply(503, {"error": "down"})
        if self.path == "/healthz":
            tick = int(time.time()) - step["age"]
            history = {"history_used": step["history"]} if step["history"] is not None else {}
            return self.reply(200, {"serving": True, "locked_down": step["locked"], "last_deadline_tick": tick,
                                    "setup_attempt": "aa" * 32, "vault_wallet_serving": True, **history, **step["chain"]})
        if self.path == "/pending":
            if server.turned_away < step["busy"]:
                server.turned_away += 1
                return self.reply(429, {"error": "pending query already in progress"})
            if step["submits"]:
                # A spend of this coordinator is sent while the poll runs.
                step["submits"].write_text("".join(
                    f'{{"v": 1, "commitment_id": "{id}", "txids": ["{id}"]}}\n' for id in step["pending"]))
            if step["pending"] is None:
                return self.reply(503, {"error": "pending down"})
            return self.reply(200, {"pending": step["pending"]})
        if self.path == "/events?since=0":
            if step["alerts"] is None:
                return self.reply(200, {"cursor": 0})
            cursor = len(step["alerts"]) if step["cursor"] is None else step["cursor"]
            return self.reply(200, {"alerts": step["alerts"], "cursor": cursor})
        return self.reply(404, {"error": "unknown"})


def guardians(stack, ports, scripts):
    servers = []
    for port, script in zip(ports, scripts):
        server = http.server.ThreadingHTTPServer((l.HOST, port), Guardian)
        server.script, server.healths, server.turned_away = script, -1, 0
        threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True).start()
        stack.callback(server.server_close)
        stack.callback(server.shutdown)
        servers.append(server)
    return servers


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


def watch(operator, sealed, folder, *args, expect, env=None, pass_fds=(), under=()):
    screen = folder / "screen"
    with screen.open("wb") as stream:
        result = subprocess.run([str(a) for a in (*under, operator, "watch", "--sealed", sealed, *args)], env=env or {}, cwd=folder,
                                stdout=stream, stderr=subprocess.PIPE, timeout=120, pass_fds=pass_fds)
    printed, said = screen.read_text(), result.stderr.decode()
    screen.unlink()
    c.insist(result.returncode == expect, f"watch exited {result.returncode}, not {expect}: {printed[-600:]} {said[-300:]}")
    c.insist(HOOK_SPEECH not in printed + said, "the hook's output reached the watch's streams")
    return printed


def records(path):
    return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []


def status(vault, scripts, *args):
    """What one `status` says and how long it takes, and how often each guardian turned a read away."""
    operator, sealed, ports, desk = vault
    with ExitStack() as stack:
        servers = guardians(stack, ports, scripts)
        started = time.monotonic()
        result = subprocess.run([operator, "status", "--sealed", sealed, *args], env={}, cwd=desk, capture_output=True,
                                timeout=150)
        return (result.returncode, result.stdout.decode().splitlines(), time.monotonic() - started,
                [server.turned_away for server in servers])


def repeated(vault):
    """The health of a guardian that is not chain-ready is read again, and the last read decides."""
    ready, catching, scanning = answer(), answer(chain=sync("catching_up")), answer(chain=sync("scanning", 0))

    def chain(**members):
        return {"vault_chain_sync": members}

    malformed = [sync("ready", -1), chain(state="ready", percent=None, automatic_escape_chain_ready=False),
                 chain(state="ready", automatic_escape_chain_ready=True)]
    code, lines, *_ = status(vault, [[catching, ready], [scanning, answer(health=False), ready],
                                     *[[answer(age=600, chain=value), ready] for value in malformed]])
    c.insist(code == 0 and all("vault coins at the tip" in line for line in lines[:5]) and lines[-1] == "status: ok",
             f"status missed the ready health recheck: {lines}")
    slow_scan = answer(chain=sync("scanning", 12), delay=5.5)
    pending = "ab" * 32
    code, lines, elapsed, _ = status(vault, [[catching], [ready], [scanning, slow_scan], [catching, answer(locked=True)],
                                             [answer(chain=sync("scanning"), pending=[pending]), answer(health=False)]],
                                     "--stale-secs", "10")
    c.insist("vault coins at the tip" in lines[1] and not any("STALE" in line for line in lines),
             f"status aged a heartbeat by the recheck period: {lines}")
    c.insist(code == 3 and lines[-1] == "status: ATTENTION" and
             "STILL CATCHING UP: AUTOMATIC ESCAPE UNAVAILABLE" in lines[0] and
             "SCANNING 12%" in lines[2] and "LOCKED DOWN" in lines[3] and "UNREACHABLE" in lines[4] and
             any(line.startswith("guardians lost 1 of 5") for line in lines) and
             "PENDING NOT SUBMITTED HERE: 1 at guardians [4]; `pending` compares them" in lines,
             f"status accepted persistent catching_up or counted it as a signing loss: {lines}")
    c.insist(16 <= elapsed < 27, f"status did not use one shared recheck period: {elapsed:.1f} s")


def slow_answers(vault):
    """Every surface of every guardian is read at once, and what one of them does not give hides nothing else. One that
    serves another reader is asked again each second, within the time of one read (`API-22`)."""
    spent = "cd" * 32
    code, lines, elapsed, asked = status(vault, [[answer(busy=2)], [answer(busy=99)], [answer(delay=12)], [answer(delay=12)],
                                                 [answer(health=None, pending=[spent], alerts=[recovery(spent)])]])
    c.insist("pending 0" in lines[0] and "PENDING UNREAD (HTTP 429)" in lines[1] and code == 3,
             f"status took a busy guardian for a lost one: {lines}")
    c.insist(1 < asked[1] <= 10, f"status asked a busy guardian too often: {asked[1]} times")
    c.insist(lines[4].endswith(": UNREACHABLE (an unexpected HTTP status), pending 1, ALERTS [RECOVERY_PATH_SPEND], history: not reported")
             and "PENDING NOT SUBMITTED HERE: 1 at guardians [4]; `pending` compares them" in lines,
             f"a failed health read hid what else a guardian said: {lines}")
    c.insist(all(line.endswith(": UNREACHABLE, history: not reported") for line in lines[2:4]) and elapsed < 19,
             f"dead guardians cost more than the time of one read: {elapsed:.1f} s, {lines}")


def reported(vault):
    unreported = "VAULT CHAIN SYNC NOT REPORTED"
    cases = [(sync("ready"), "vault coins at the tip"), (sync("stalled", 100), "SCAN STALLED 100%"),
             (sync("never_synced"), "NEVER SYNCED"), ({}, unreported), (sync("scanning", 101), unreported)]
    code, lines, *_ = status(vault, [[answer(chain=value)] for value, _ in cases])
    c.insist(code == 3 and lines[-1] == "status: ATTENTION" and
             all(label in lines[i] for i, (_, label) in enumerate(cases)), f"status chain sync: {lines}")
    # A row that contradicts itself, one without a time, a link without a row, and an answer without the latch.
    first = [{"member": 0, "ok": ok, "failing_since": since} for ok, since in ((True, PIN), (False, "soon"), (False, None))]
    wrong = [{"peers": rows(0)[1:]}, {"locked_down": None},
             *({"peers": [row, *rows(node)[1:]]} for node, row in enumerate(first, 2))]
    code, lines, *_ = status(vault, [[answer(chain=sync("ready") | members)] for members in wrong])
    c.insist(code == 3 and all(line.endswith(": UNREACHABLE (unreadable reply), pending 0, history: not reported") for line in lines[:5]),
             f"status took a health answer that contradicts itself or lacks a part: {lines}")


def chain_alerts(vault):
    ready, (operator, sealed, ports, desk) = answer(), vault
    log = desk / "watch-chain.jsonl"
    with ExitStack() as stack:
        guardians(stack, ports, [
            [ready],
            [answer(chain=sync("stalled", 40)), answer(chain=sync("stalled", 41)),
             answer(health=False), ready],
            [answer(chain={}), answer(chain=sync("never_synced")), ready],
            *([[ready]] * 2),
        ])
        printed = watch(operator, sealed, desk, "--journal", desk / "journal", "--count", 4, "--interval", 0, "--log", log, expect=3)
    moves = [(row["key"], row["state"], row["level"]) for row in records(log) if row["class"] == ESCAPE]
    c.insist(moves == [
        ("guardian 1", "raised", "stalled"), ("guardian 2", "raised", "not reported"),
        ("guardian 2", "raised", "never_synced"), ("guardian 2", "cleared", "never_synced"),
        ("guardian 1", "cleared", "stalled"),
    ], f"watch Automatic Escape transitions differ: {moves}")
    c.insist("watch: poll 3: 4 of 5 guardians can sign, 3 alert(s) active" in printed,
             "watch dropped the Automatic Escape alert while its guardian was unreachable")


def history_reports(vault):
    labels = {0: "history: less than 50 percent used", 50: "history: 50 percent or more used",
              80: "history: 80 percent or more used", 95: "history: 95 percent or more used"}
    for value in (0, 50, 80, 95, 79, 100, "80", None):
        code, lines, *_ = status(vault, [[answer(history=value)], [answer()], [answer()]])
        label = labels.get(value, "history: not reported")
        c.insist(label in lines[0] and code == (0 if value in (0, 50) else 3), f"status history level: {lines}")
        text = lines[0].split("history:", 1)[1].split(",", 1)[0]
        c.insist("history:" + text == label, f"status repeated a peer's history number: {text}")
    full, offline, locked, low = answer(history=80), answer(health=False), answer(locked=True), answer(history=50)
    for nodes, soon in [
        ([full, full, low], True), ([full, offline, low], True), ([full, locked, low], True),
        ([full, low, low], False), ([offline, offline, low], False),
    ]:
        _, lines, *_ = status(vault, [[node] for node in nodes])
        c.insist(("The vault needs a successor soon." in lines) == soon, f"status history quorum: {lines}")

    operator, sealed, ports, desk = vault
    log = desk / "watch-history.jsonl"
    with ExitStack() as stack:
        script = [low, full, full, answer(history=95), answer(history=None), offline, low]
        guardians(stack, ports, [script, [low], [low]])
        printed = watch(operator, sealed, desk, "--journal", desk / "journal", "--count", len(script),
                        "--interval", 0, "--log", log, expect=3)
    moves = [(row["key"], row["state"], row["level"]) for row in records(log) if row["class"] == HISTORY]
    c.insist(moves == [("guardian 0", state, level) for state, level in [
        ("raised", "80 percent or more"), ("raised", "95 percent or more"),
        ("raised", "not reported"), ("cleared", "not reported"),
    ]] and "watch: poll 6: 2 of 3 guardians can sign, 3 alert(s) active" in printed,
             f"watch history transitions differ: {moves}, {printed}")


def forget(desk):
    """The next run meets other queues, so it starts without what this record's watch consumed."""
    for path in desk.glob("journal.*.watch"):
        path.unlink()


def raises(log, *classes):
    """What a run told of these classes, in order."""
    return [(row["class"], row["state"], row["key"], row["level"]) for row in records(log) if row["class"] in classes]


def rows(index, *failing, since=PIN):
    """The peer rows of one guardian (`API-19`)."""
    return [{"member": member, "ok": member not in failing, "failing_since": since if member in failing else None}
            for member in range(5) if member != index]


def links(ports, operator, sealed, desk, journal, healthy):
    """One alert for each link that a guardian reports as failing. Only that guardian's own word ends it."""
    def report(since):
        return answer(chain={**sync("ready"), "peers": rows(1, *([2] if since else []), since=since)})

    log = desk / "watch-links.jsonl"
    with ExitStack() as stack:
        guardians(stack, ports, [[healthy], [report(None), report(1757456380), report(1757456999), answer(health=False),
                                             report(None)], *([[healthy]] * 3)])
        printed = watch(operator, sealed, desk, *journal, "--count", 5, "--interval", 0, "--log", log, expect=3)
    moves = raises(log, LINK)
    c.insist(moves == [(LINK, "raised", "guardian 1 peer 2", "failing"), (LINK, "cleared", "guardian 1 peer 2", "failing")]
             and "poll 4: 4 of 5 guardians can sign, 3 alert(s) active" in printed and "17574" not in printed,
             f"watch peer links differ: {moves}")


def crowded(ports, operator, sealed, desk, journal, healthy, spent):
    """A guardian's list says nothing by its length, and one more foreign id in it raises the alert again."""
    log, moved = desk / "crowded.jsonl", [*CROWD[1:], "dd" * 32]
    with ExitStack() as stack:
        guardians(stack, ports, [
            [answer(alerts=[recovery(spent)] * 2)], [healthy, answer(alerts=[recovery(spent)])], [healthy],
            [answer(pending=CROWD), answer(pending=moved), answer(pending=moved[1:]), healthy], [healthy]])
        printed = watch(operator, sealed, desk, *journal, "--count", 4, "--interval", 0, "--log", log, "--on-alert",
                        hook(desk), expect=3)
    calls = desk / "hook.calls"
    told = re.sub(r'"at":\d+', "", printed + log.read_text() + calls.read_text())
    c.insist(str(PIN) not in told and str(PIN - 1) not in told, f"watch told how many ids a guardian lists: {told}")
    foreign, spend = "UNREQUESTED_PENDING_COMMITMENT", "RECOVERY_PATH_SPEND"
    moves = [(line["class"], line["state"], line["key"]) for line in records(log)]
    c.insist(moves == [(foreign, "raised", "guardian 3"), (spend, "raised", "guardian 0"), (foreign, "raised", "guardian 3"),
                       (spend, "raised", "guardian 1"), (foreign, "cleared", "guardian 3")]
             and len(calls.read_text().splitlines()) == 4,
             f"watch missed a second foreign commitment or a guardian that reports a Recovery spend: {moves}")
    calls.unlink()


def stage(root, node, operator, inventory, members=5):
    """A sealed vault, the ports where its guardians would serve, and a desk whose record holds one commitment."""
    ports = l.available_ports(members)
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16).hex().encode()).decode()}
    (root / "vault").mkdir()
    vault = k.ceremony(root / "vault", node, operator, inventory, ports=ports, backends=["127.0.0.1:8332"] * members,
                       hosts=[l.HOST] * members, secrets_for=lambda _: auth)
    # The stand-ins answer for the sealed guardians, and node i serves where its guardian was spawned.
    with vault:
        spawned = [guardian.spawn_index for guardian in vault.guardians]
        ports = [ports[index] for index in spawned]
    desk = root / "desk"
    desk.mkdir()
    (desk / "journal").write_text("aa" * 32 + "\n")
    Guardian.screens |= dict.fromkeys(ports, desk / "screen")
    return vault.sealed, ports, desk


def reads(root, node, operator, inventory):
    """How a poll reads the guardians. It waits for them most of the time, so the cases run side by side."""
    def run(case, vault):
        case(vault)
        c.scan_evidence(vault[3], inventory)

    vaults = []
    for case in (cases := (slow_answers, repeated, reported, chain_alerts, history_reports)):
        (root / case.__name__).mkdir()
        vaults.append((operator, *stage(root / case.__name__, node, operator, inventory,
                                       members=3 if case is history_reports else 5)))
    with ThreadPoolExecutor(len(cases)) as pool:
        for job in [pool.submit(run, *work) for work in zip(cases, vaults)]:
            job.result()
    print("reads: Automatic Escape readiness, repeated health reads, busy and dead guardians: PASS")


def check(root, node, operator, inventory):
    sealed, ports, desk = stage(root, node, operator, inventory)
    ours, theirs, spent = "aa" * 32, "bb" * 32, "cc" * 32
    healthy = answer(pending=[ours])
    scripts = [
        [healthy, answer(alerts=[recovery(spent)]), answer(health=False), answer(pending=[ours], alerts=[recovery(spent)])],
        [healthy, answer(health=False), answer(health=False), healthy],
        [healthy, answer(locked=True), answer(health=False), healthy],
        [healthy, answer(pending=[ours, theirs]), answer(age=600, pending=None), healthy],
        [healthy, answer(alerts=[stale(1, 2)]), answer(alerts=[stale(1, 5)]), answer(alerts=[stale(1, 5)])],
    ]
    log, journal = desk / "watch.jsonl", ("--journal", desk / "journal")
    crowded(ports, operator, sealed, desk, journal, healthy, spent)
    forget(desk)
    links(ports, operator, sealed, desk, journal, healthy)
    with ExitStack() as stack, (desk / "journal").open() as inherited:
        guardians(stack, ports, scripts)
        printed = watch(operator, sealed, desk, *journal, "--count", 4, "--interval", 0, "--log", log,
                        "--on-alert", hook(desk, failing="LOCKED_DOWN", inherited=inherited.fileno()),
                        "--burst", 3, expect=3, pass_fds=(inherited.fileno(),))
    c.insist(not (desk / "hook.inherited").exists(), "the hook inherited an open descriptor")
    lines = records(log)
    forget(desk)
    moves = [(line["class"], line["state"], line["key"], line["level"]) for line in lines]
    down, quorum, unreachable = "GUARDIAN_UNREACHABLE_OR_STALE", "QUORUM_LOSSES_REDUCED", "unreachable (an unexpected HTTP status)"
    c.insist(moves == [
        (down, "raised", "guardian 1", unreachable),
        (quorum, "raised", "federation", "1 lost"),
        ("LOCKED_DOWN", "raised", "guardian 2", "latched"),
        ("UNREQUESTED_PENDING_COMMITMENT", "raised", "guardian 3", "unrequested"),
        ("RECOVERY_PATH_SPEND", "raised", "guardian 0", "reported by 1 of 5"),
        ("LOCKED_DOWN", "hook-failed", "guardian 2", "latched"),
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
        ("UNREQUESTED_PENDING_COMMITMENT", "cleared", "guardian 3", "unrequested"),
    ], f"watch transitions differ: {moves}. Hook outcomes: {[row['hook'] for row in lines if 'hook' in row]}")
    c.insist({line["class"] for line in lines} == set(CLASSES), "a watch alert class was never raised")
    c.insist(all(line["at"] > 0 and line["summary"] for line in lines), "a watch line lacks its time or summary")
    c.insist(lines[9]["live"] == 1 and lines[9]["threshold"] == 3 and lines[9]["guardians"] == [0, 1, 2, 3],
             f"quorum line: {lines[9]}")
    c.insist(lines[5]["hook"] == "exit 7", "the failing hook was not recorded")
    c.insist(lines[3]["guardian"] == 3 and lines[10]["guardian"] == 4, "unrequested or burst detail")
    calls = [row.split("\t") for row in (desk / "hook.calls").read_text().splitlines()]
    raised = [line for line in lines if line["state"] == "raised"]
    c.insist([call[0] for call in calls] == [line["class"] for line in raised]
             and all(call[0] == call[1] and json.loads(call[3]) == line and call[2] == line["summary"] and call[3] == call[4]
                     for call, line in zip(calls, raised)),
             "the hook was not called once per raised alert with its class, summary and line")
    told = printed + log.read_text() + (desk / "hook.calls").read_text()
    c.insist(not any(text in told for text in (HOSTILE, theirs, spent, "HTTP 503")), f"watch repeated what a guardian chose: {told}")
    c.insist(printed.splitlines()[-1] == "watch: ATTENTION, 10 alert(s) raised"
             and printed.count("watch: poll ") == 4, f"watch summary: {printed[-300:]}")

    # One clean poll: no line, no hook, exit 0. A guardian that answers nothing is unreachable.
    quiet = desk / "quiet.jsonl"
    with ExitStack() as stack:
        guardians(stack, ports[:4], [[healthy]] * 4)
        watch(operator, sealed, desk, *journal, "--once", "--log", quiet, expect=3)
    c.insist([(line["class"], line["key"], line["level"]) for line in records(quiet)] == [
        ("GUARDIAN_UNREACHABLE_OR_STALE", "guardian 4", "unreachable"), ("QUORUM_LOSSES_REDUCED", "federation", "1 lost")],
        "a silent guardian is not unreachable")
    quiet.unlink()
    with ExitStack() as stack:
        guardians(stack, ports, [[healthy]] * 5)
        printed = watch(operator, sealed, desk, *journal, "--once", "--log", quiet, "--on-alert",
                        hook(desk), expect=0)
    c.insist(printed.endswith("watch: ok\n") and quiet.read_text() == "", "a healthy poll wrote an alert")

    fresh = desk / "fresh-journal"
    for command in (("status",), ("watch", "--once")):
        fresh.write_text("")
        with ExitStack() as stack:
            guardians(stack, ports, [[answer(pending=[theirs], submits=fresh)], *([[answer()]] * 4)])
            result = subprocess.run([str(a) for a in (operator, *command, "--sealed", sealed, "--journal", fresh)],
                                    env={}, cwd=desk, capture_output=True, timeout=60)
        c.insist(result.returncode == 0, f"an own spend taken for a foreign one by {command[0]}: "
                 f"{result.stdout.decode()[-600:]}")

    # Each of these is a guardian's own text, number, order, repeat or length.
    with ExitStack() as stack:
        peers = {**sync("ready"), "peers": rows(0, 1, 2, 4)}
        alerts = [{"kind": HOSTILE}, stale(1, PIN), {"kind": HOSTILE}, recovery(spent), stale(1, PIN)]
        guardians(stack, ports, [[answer(alerts=alerts, chain=peers)], [answer(health=False)], [answer(alerts=None)],
                                 [answer(pending=CROWD[::-1])], [answer(age=PIN, pending=[theirs] * 3)]])
        result = subprocess.run([operator, "status", "--sealed", sealed], env={}, cwd=desk, capture_output=True,
                                timeout=60)
    told = result.stdout.decode()
    c.insist(result.returncode == 3 and all(text in told for text in (
        "EVENTS UNREAD (unreadable reply), ALERTS [CHANNEL_FRESHNESS_REJECT, RECOVERY_PATH_SPEND, UNKNOWN], DELIVERY FAILING to members [1, 2, 4]\n",
        "UNREACHABLE (an unexpected HTTP status), history: not reported\n", "EVENTS UNREAD (unreadable reply)\n", "pending more than 512\n",
        "heartbeat older than 60 s STALE", "pending 1\n",
        "PENDING NOT SUBMITTED HERE: more than 512 at guardians [3, 4]; `pending` compares them\n"))
        and HOSTILE not in told and str(PIN) not in re.sub(r"127\.0\.0\.1:\d+", "", told),
        f"status repeated what a guardian chose: {told}")

    # A long `--stale-secs` leaves an old heartbeat healthy, and its age still untold.
    with ExitStack() as stack:
        guardians(stack, ports, [[answer(age=PIN)], [answer(age=-PIN)], *([[answer(age=400)]] * 3)])
        result = subprocess.run([operator, "status", "--sealed", sealed, "--stale-secs", "9000"], env={}, cwd=desk,
                                capture_output=True, timeout=60)
    told = result.stdout.decode()
    c.insist("heartbeat older than 512 s, " in told and "heartbeat 0 s ago" in told
             and re.search(r"heartbeat (39[89]|4\d\d) s ago", told)
             and "STALE" not in told and str(PIN) not in re.sub(r"127\.0\.0\.1:\d+", "", told),
             f"status told the age of an old heartbeat: {told}")

    for command in (("status",), ("pending",), ("watch", "--once")):
        result = subprocess.run([str(a) for a in (operator, *command, "--sealed", sealed, "--journal", desk / "jurnal")],
                                env={}, cwd=desk, capture_output=True, timeout=60)
        c.insist(result.returncode == 1 and b"jurnal does not exist" in result.stderr and not result.stdout,
                 f"a missing record was read as an empty one: {result}")

    # `OPR-53`: what the guardians hold, against each other and the record.
    fresh.write_text("")
    for scripts, record, said in (
            ([[answer(pending=[theirs, spent], submits=fresh)], *([[answer(pending=[theirs])]] * 3),
              [answer(pending=[theirs, HOSTILE])]], fresh,
             ("node 4: PENDING UNREAD (unreadable reply)\n",
              f"{spent}: DIVERGENT: at nodes [0], not at nodes [1, 2, 3], unread at nodes [4]")),
            ([[answer(pending=[theirs])]] * 5, desk / "journal",
             ("node 4: pending 1\n  unrecognized 1\n",
              "unrecognized 1: agreed across all 5; UNRECOGNIZED: not in this record\n", "do not guess")),
            # The list that is longer than a guardian can hold gives no name, and is compared all the same.
            ([[answer(pending=[theirs, spent, ours])], *([[answer(pending=[ours, spent])]] * 3),
              [answer(pending=[*CROWD, theirs, ours, ours])]], desk / "journal",
             (f"node 0: pending 3\n  {ours}\n  unrecognized 1\n  unrecognized 2\nnode 1: pending 2\n  {ours}\n  unrecognized 2\n",
              "node 4: pending more than 512; not every unrecognized one is shown\n"
              f"  {ours}\n  unrecognized 1\n{ours}: agreed across all 5\n"
              "unrecognized 1: DIVERGENT: at nodes [0, 4], not at nodes [1, 2, 3]; UNRECOGNIZED: not in this record\n"
              "unrecognized 2: DIVERGENT: at nodes [0, 1, 2, 3], not at nodes [4]; UNRECOGNIZED", "do not guess")),
            # Two full lists with nothing in common would give twice as many names.
            ([[answer(pending=CROWD[:512])], [answer(pending=CROWD[512:1024])], *([[healthy]] * 3)], desk / "journal",
             ("node 0: pending 512; not every unrecognized one is shown\n",
              "node 1: pending 512; not every unrecognized one is shown\n", "\nunrecognized 512: DIVERGENT: at nodes ",
              "do not guess"))):
        with ExitStack() as stack:
            guardians(stack, ports, scripts)
            result = subprocess.run([str(a) for a in (operator, "pending", "--sealed", sealed, "--journal", record)],
                                    env={}, cwd=desk, capture_output=True, timeout=60)
        printed = result.stdout.decode()
        c.insist(record == fresh or not re.search("[0-9a-f]{64}", printed.replace(ours, "")) and str(PIN) not in printed,
                 f"pending repeated an id that a guardian chose: {printed[-3000:]}")
        c.insist(result.returncode == 0 and all(text in printed for text in said) and HOSTILE not in printed
                 and "unrecognized 513" not in printed
                 and ("UNRECOGNIZED" in printed) == (record != fresh), f"pending: {result}")

    slow = desk / "slow-hook.sh"
    sleep = shlex.quote(shutil.which("sleep"))

    def timed_out(seconds, fault=None):
        """One poll with a hook of `seconds` that may take one: whether it came to its end, and the rest of the promise."""
        slow.write_text("#!/bin/sh\ntrap '' TERM\nprintf '%s' \"$BTC_POLICY_TEST_MARKER\" > hook.env\n"
                        f"{sleep} {seconds}\n: > hook.finished\n")
        slow.chmod(0o700)
        quiet.unlink()
        under = () if fault is None else (shutil.which("strace"), "-f", "-qq", "-o", "/dev/null", "-e", f"inject={fault}")
        with ExitStack() as stack:
            guardians(stack, ports, [[answer(pending=[theirs])], *([[healthy]] * 4)])
            started = time.monotonic()
            watch(operator, sealed, desk, *journal, "--once", "--log", quiet, "--on-alert", slow,
                  "--hook-secs", 1, expect=3, env={"BTC_POLICY_TEST_MARKER": "inherited-marker"}, under=under)
            elapsed = time.monotonic() - started
        finished = (desk / "hook.finished").exists()
        (desk / "hook.finished").unlink(missing_ok=True)
        return finished, ((desk / "hook.env").read_text() == "" and (finished or elapsed < seconds - 1)
                          and records(quiet)[1]["hook"] == "killed after 1 s")

    # Also where the kernel gives no descriptor of a process, or cannot signal a group through one.
    for fault in (None, "pidfd_open:error=ENOSYS", "pidfd_send_signal:error=EINVAL"):
        c.insist(timed_out(5, fault) == (False, True),
                 "watch inherited the parent environment or let a timed-out hook finish")
    # Once the runtime has reaped the hook, its PID can be that of another process.
    for fault in ("waitid:error=ECHILD", "pidfd_send_signal:error=ESRCH"):
        c.insist(timed_out(2, fault) == (True, True), "watch killed by the PID of a hook that was reaped")

    for status, args, reason in ((2, ("--once", "--count", 2), "--once and --count exclude each other"),
                                 (2, ("--count", 0), "--count must be at least 1"),
                                 (2, ("--once", "--once"), "--once given more than once"),
                                 (2, ("--interval", "soon"), "--interval must be a whole number"),
                                 (1, ("--log", desk / "missing" / "log"), "cannot append to"),
                                 (2, ("--once", "--follow", 1), "unknown option --follow")):
        refused = subprocess.run([str(a) for a in (operator, "watch", "--sealed", sealed, *args)], env={},
                                 cwd=desk, capture_output=True, timeout=60)
        c.insist(refused.returncode == status and reason in refused.stderr.decode() and not refused.stdout,
                 f"watch {args}: {refused}")
    c.scan_evidence(desk, inventory)
    print("watch: alert transitions, hook calls, log lines and refusals: PASS")
