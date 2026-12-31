"""What `btc-policy-operator watch` consumes from the guardians' alert queues, and what it remembers of it.

The scripted guardians of `watch.py` answer `/events` with one queue per poll (`OPR-87`, `CNF-179`)."""

from contextlib import ExitStack
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
from watch import Guardian, answer, guardians, recovery, records, stage, stale, watch

EVENTS = DOWN, SPENT, MOVED, GAP, BURST = ("GUARDIAN_UNREACHABLE_OR_STALE", "RECOVERY_PATH_SPEND", "UNRECOGNIZED_SPEND",
                                           "EVENT_GAP", "CHANNEL_FRESHNESS_REJECT_BURST")
QUIET = answer()


def txid(name):
    return hashlib.sha256(str(name).encode()).hexdigest()


def moved(name):
    return recovery(txid(name), MOVED)


def polls(vault, name, scripts, *args, expect=3):
    """One run over these queues; what it told of the events, as (class, state, guardian, level) for each poll."""
    operator, sealed, ports, desk = vault
    log = desk / f"{name}.jsonl"
    log.unlink(missing_ok=True)
    with ExitStack() as stack:
        guardians(stack, ports, [*scripts, *([[QUIET]] * (5 - len(scripts)))])
        printed = watch(operator, sealed, desk, "--count", max(map(len, scripts)), "--interval", 0, "--log", log, *args,
                        expect=expect)
    told, lines = [[]], []
    for text in printed.splitlines():
        if text.startswith("watch: poll "):
            told.append([])
        elif text.startswith("{"):
            lines.append(row := json.loads(text))
            if row["class"] in EVENTS:
                told[-1].append((row["class"], row["state"], row["guardian"], row["level"]))
    c.insist(lines == records(log), f"{name}: the log and the output differ")
    chosen = [value for script in scripts for step in script for event in step["alerts"] or ()
              for value in (event.get("spend_txid"), event.get("skew_secs")) if value]
    c.insist(not any(str(value) in printed for value in chosen), f"watch repeated what a guardian chose: {printed[-900:]}")
    return (told[:-1] if expect >= 0 else told), printed


def consumed(vault):
    """`CNF-179`: one guardian's queue over fourteen polls."""
    alone = "reported by 1 of 5"
    # A peer chooses the time that `skew_secs` repeats, up to 64 bits. It must not hide the spends beside it.
    first = [recovery(txid("a")), moved("b"), stale(1, 1, 2 ** 64 - 1)]
    noise, crowd = [stale(1, 2)] * 1024, [moved(number) for number in range(1025)]
    script = [answer(alerts=alerts, cursor=cursor) for alerts, cursor in (
        ([], 0), (first, 3), (first, 3), ([*first[:2], stale(1, 2)], 3), (noise, 1030), (noise, 1033),
        (crowd[:1024][::-1], 2057), (crowd[1:][::-1], 2058), (crowd[1:][::-1], 2058), (crowd, 5000), ([stale(5, 1)], 5000),
        (crowd[1:], 2058), (crowd[1:1024], 2057), ([recovery(txid("a")), recovery(txid(1024)), moved("b")], 2060))]
    told, printed = polls(vault, "queue", [script])
    unread = [(DOWN, state, 0, "alerts not read") for state in ("raised", "cleared")]
    c.insist(told[:4] == [[], [(SPENT, "raised", 0, alone), (MOVED, "raised", 0, alone)], [], []]
             and told[6:9] == [[(MOVED, "raised", 0, alone)], [(MOVED, "raised", 0, alone)], []]
             and told[13] == [(SPENT, "raised", 0, alone)], f"watch lost or repeated a spend: {told}")
    c.insist(told[4:6] == [[(GAP, "raised", 0, "alerts dropped")], []]
             and told[12] == [(GAP, "raised", 0, "cursor went back")], f"watch did not tell of lost events: {told}")
    c.insist(told[9:12] == [unread[:1], [], unread[1:]], f"watch took an unreadable queue: {told}")
    c.insist("poll 10: 5 of 5 guardians can sign, 1 alert(s) active" in printed, "an unread queue cost a signer")


def last_words(vault):
    """What a guardian listed is told and consumed, also when its health is not read in the same poll."""
    told, _ = polls(vault, "last-words", [[answer(health=None, alerts=[recovery(txid("a"))])]])
    c.insist(told == [[(DOWN, "raised", 0, "unreachable (an unexpected HTTP status)"),
                       (SPENT, "raised", 0, "reported by 1 of 5")]], f"a failed health read lost a spend: {told}")


def explained(vault):
    """The record explains a spend by its transaction id, also one written while the poll runs, and never a Recovery."""
    fresh = vault[3] / "explained"
    fresh.write_text("")
    own = answer(pending=[txid("own")], submits=fresh, alerts=[moved("own")])
    told, _ = polls(vault, "explained", [[own, own], *([QUIET, answer(alerts=[event])] for event in (
        recovery(txid("own")), moved("other")))], "--journal", fresh)
    c.insist(told == [[], [(kind, "raised", node, "reported by 1 of 5") for node, kind in ((1, SPENT), (2, MOVED))]], f"watch explained a spend wrongly: {told}")

    # The hook of each foreign spend takes the record away or puts it back. What was read of it still counts.
    operator, sealed, ports, desk = vault
    journal, _ = record(vault, "away")
    journal.write_text(fresh.read_text())
    said, mv = desk / "said", shutil.which("mv")
    swap = hook(vault, "away", f"if [ -e {journal} ]; then {mv} {journal} {journal}.1; else {mv} {journal}.1 {journal}; fi")
    steps = [answer(alerts=[moved(name) for name in names]) for names in (["a"], ["a", "own"], ["a", "own", "b"], ["a", "own", "b", "c"], ["a", "own", "b", "c"])]
    with ExitStack() as stack:
        guardians(stack, ports, [steps, *([[QUIET]] * 4)])
        printed = watch(operator, sealed, desk, "--count", len(steps), "--interval", 0, "--journal", journal, *swap, expect=3,
                        under=("/bin/sh", "-c", f'exec "$@" 2>{said}', "sh"))
    c.insist(printed.count('"state":"raised"') == 3 and said.read_text().count("goes on with what it read of it before") == 2,
             f"a watch whose record went away: {printed}{said.read_text()}")


def agreed(vault):
    """The level says how many guardians report the same spend."""
    def step(*names):
        return answer(alerts=[moved(name) for name in names])

    told, _ = polls(vault, "agreed", [[step("s"), step("s", node), step("s", node, "v", *(["w"] if node == 0 else []))]
                                      for node in range(3)])
    c.insist(told == [[(MOVED, "raised", node, f"reported by {level} of 5") for node, level in enumerate(levels)]
                      for levels in ("333", "111", ("1 to 3", 3, 3))], f"watch agreement differs: {told}")


def freshness(vault):
    """The first count of a run, 0 included, and the first after a pause are a baseline; the rises of all peers add up.
    A queue that dropped events gives no count to a peer it does not name, and one that is not read ends no burst."""
    def step(*counts, **more):
        return answer(alerts=[stale(peer, count) for peer, count in enumerate(counts)], **more)

    def both(count, **more):
        return answer(alerts=[stale(1, count), stale(1, 1)], **more)

    told, _ = polls(vault, "freshness", [
        [both(4), both(7), both(7), both(7, delay=5)],
        [step(5, 0, 5), step(7, 0, 7), step(7, 0, 7), step(7, 0, 7, delay=5)],
        [step(0, 40), step(0, 40), step(0, 40), step(0, 43, delay=5)],
        [step(10, cursor=5), step(12, 1, cursor=6), step(12, 1, cursor=6)],
        [QUIET, step(3), answer(alerts=None), step(3, delay=5)]], "--burst-secs", 4)
    dropped = [row for poll in told for row in poll if row[2] == 3]
    c.insist(dropped == [(GAP, "raised", 3, "alerts dropped")], f"watch counted rejects of a queue that dropped events: {dropped}")
    raised, cleared = ([(BURST, state, node, "burst") for node in (0, 1, 4)] for state in ("raised", "cleared"))
    unread, read = ((DOWN, state, 4, "alerts not read") for state in ("raised", "cleared"))
    c.insist(told == [[(GAP, "raised", 3, "alerts dropped")], raised, [unread], [read, *cleared]],
             f"watch reject bursts differ: {told}")


def record(vault, name):
    """A new record and the watch file that belongs beside it."""
    journal = vault[3] / name
    journal.write_text("")
    return journal, vault[3] / f"{name}.{vault[1].joinpath('manifest-hash.txt').read_text()[:16]}.watch"


def hook(vault, name, body):
    script = vault[3] / f"{name}.sh"
    script.write_text(f"#!/bin/sh\n{body}\n")
    script.chmod(0o700)
    return "--on-alert", script


def remembered(vault):
    """With a record, a later run tells only what is new, and judges a silent guardian by its last answer."""
    journal, file = record(vault, "remembered")
    queue, one = [recovery(txid("a")), moved("b")], "reported by 1 of 5"
    old = [(SPENT, "raised", 0, one), (MOVED, "raised", 0, one)]
    kept = "--journal", journal
    for alerts, args, wanted in ((queue, kept, old), (queue, kept, []), ([*queue, moved("c")], kept, old[1:]), (queue, (), old)):
        told, _ = polls(vault, "remembered", [[answer(alerts=alerts)]], *args, expect=3 if wanted else 0)
        c.insist(told == [wanted], f"a later run did not go on from the last: {told}")
    digests = [hashlib.sha256(f"{kind}\n{txid(name)}\n{txid(name)}:0".encode()).hexdigest() + "+"
               for kind, name in ((MOVED, "c"), (MOVED, "b"), (SPENT, "a"))]
    held = json.loads(file.read_text())
    c.insist(held == {"v": 1, "manifest_hash": vault[1].joinpath("manifest-hash.txt").read_text().strip(), "nodes": [
        {"cursor": 3, "spends": digests}, *([{"cursor": 0, "spends": []}] * 4)]} and file.stat().st_mode & 0o777 == 0o600,
        f"the watch file holds more or less than cursors and hashes: {held}")
    told, _ = polls(vault, "remembered", [[answer(health=False)], [answer(alerts=queue[1:])]], *kept)
    c.insist(told[0][1:] == [(MOVED, "raised", 1, "reported by 2 of 5")], f"a silent guardian's last answer: {told}")


def interrupted(vault):
    """Events are kept as consumed only after their lines, whatever ends the run or the write."""
    operator, sealed, ports, desk = vault
    journal, file = record(vault, "interrupted")
    kept, spend = ("--journal", journal), (MOVED, "raised", 0, "reported by 1 of 5")
    script = [[answer(alerts=[moved("a")])]]
    # The hook runs after the lines and before the file is replaced.
    first, _ = polls(vault, "killed", script, *kept, *hook(vault, "kill", "kill -9 $PPID"), expect=-9)
    again, _ = polls(vault, "killed", script, *kept)
    c.insist(first == again == [[spend]], f"a killed watch lost an event: {first}, {again}")

    journal, file = record(vault, "blocked")
    kept = "--journal", journal
    first, _ = polls(vault, "blocked", [script[0] * 2], *kept, *hook(vault, "block", f"{shutil.which('mkdir')} -p {file}.new/full"))
    shutil.rmtree(f"{file}.new")
    again, _ = polls(vault, "blocked", script, *kept)
    c.insist(first == [[spend], []] and again == [[spend]], f"a replacement that failed: {first}, {again}")

    # Nobody hears the line of the first event, and the queue drops the event before the next run.
    journal, file = record(vault, "unheard")
    called, log = desk / "unheard.called", desk / "heard.jsonl"
    with open("/dev/full", "wb") as full, ExitStack() as stack:
        guardians(stack, ports, [script[0], *([[QUIET]] * 4)])
        by_log, unheard = (subprocess.run([str(a) for a in (operator, "watch", "--sealed", sealed, "--once", *args)], env={},
                                          cwd=desk, stdout=full, stderr=subprocess.PIPE, timeout=60) for args in (
            ("--log", log), ("--log", "/dev/full", "--journal", journal, *hook(vault, "unheard", f": > {called}"))))
    c.insist(by_log.returncode == 3 and [row["class"] for row in records(log)] == [MOVED], f"a log alone was not enough: {by_log}")
    c.insist(unheard.returncode == 1 and called.exists() and b"nothing took a line" in unheard.stderr,
             f"a watch that nobody can hear did not end after its hooks: {unheard}")
    with open("/dev/full", "wb") as full, ExitStack() as stack:
        guardians(stack, ports, [[QUIET]] * 5)
        quiet = subprocess.run([str(a) for a in (operator, "watch", "--sealed", sealed, "--once", "--log", log)], env={}, cwd=desk,
                               stdout=full, stderr=subprocess.PIPE, timeout=60)
    c.insist(quiet.returncode == 1 and b"did not take the last line" in quiet.stderr, f"a quiet watch whose last line was lost: {quiet}")
    told, _ = polls(vault, "unheard", [[answer(alerts=[moved(number) for number in range(1024)], cursor=1025)]],
                    "--journal", journal)
    c.insist(told == [[spend, (GAP, "raised", 0, "alerts dropped")]], f"an event was kept as consumed before its line: {told}")


def halfheard(vault):
    """One output that takes a line is enough. A line that it took in part is ended before the next one."""
    operator, sealed, ports, desk = vault
    journal, file = record(vault, "halfheard")
    out, log, limit = desk / "screen", desk / "halfheard.jsonl", 64 * 512
    # The first line meets the limit on a file's size. Then there is room again, and the log takes nothing more.
    out.write_bytes(b"\n" * (limit - 20))
    log.write_text('{"at":')  # What an earlier run left.
    tail, cat, mv, ln = map(shutil.which, ("tail", "cat", "mv", "ln"))
    swap = hook(vault, "swap", f"[ ! -e {log}.1 ] || exit 0\n{tail} -c 20 {out} > {out}.1\n{cat} {out}.1 > {out}\n"
                               f"{mv} {log} {log}.1\n{ln} -s /dev/full {log}")
    with out.open("ab") as stream, ExitStack() as stack:
        guardians(stack, ports, [[answer(alerts=[moved(name) for name in "abc"[:count]]) for count in (1, 2, 3)],
                                 *([[QUIET]] * 4)])
        ended = subprocess.run(["/bin/sh", "-c", 'trap "" XFSZ; ulimit -f 64; exec "$@"', "sh", *map(str, (
            operator, "watch", "--sealed", sealed, "--journal", journal, "--count", 3, "--interval", 0, "--log", log, *swap))],
            env={}, cwd=desk, stdout=stream, stderr=subprocess.PIPE, text=True, timeout=60)
    first, *rows = out.read_text().splitlines()
    out.unlink()
    broken, line = Path(f"{log}.1").read_text().splitlines()
    c.insist(ended.returncode == 3 and [row[:6] for row in rows] == ["watch:", '{"at":'] * 2 + ["watch:"] * 2
             and len(first) == 20 and line.startswith(first) and broken == '{"at":' and json.loads(line)["class"] == MOVED
             and ended.stderr.count("did not take a line") == 2 and json.loads(file.read_text())["nodes"][0]["cursor"] == 3,
             f"a line that one output took was raised again or lost: {rows} {ended}")


def refused(vault):
    """Each of these ends the command before its first poll, and before the log is touched."""
    operator, sealed, ports, desk = vault
    journal, file = record(vault, "refused")
    kept = "--journal", journal
    polls(vault, "refused", [[QUIET]], *kept, expect=0)
    good, lock = file.read_text(), Path(f"{file}.lock")

    def attempt(what, reason, *args):
        result = subprocess.run([str(a) for a in (operator, "watch", "--sealed", sealed, "--once", *kept, *args)], env={},
                                cwd=desk, capture_output=True, timeout=60)
        c.insist(result.returncode == 1 and reason in result.stderr.decode() and not result.stdout,
                 f"watch was not refused for {what}: {result}")

    for what, text, mode, reason in (("another vault", re.sub('"[0-9a-f]{64}"', f'"{txid(0)}"', good), 0o600, "another vault"),
                                     ("a damaged file", good[:-9], 0o600, "is damaged"), ("an empty file", "", 0o600, "is damaged"),
                                     ("a shared file", good, 0o644, "not owner-only")):
        file.write_text(text)
        file.chmod(mode)
        attempt(what, reason)
        c.insist(file.read_text() == text, f"{what} was replaced")
    file.unlink()
    file.mkdir()
    attempt("a folder", "not a regular file")
    file.rmdir()
    for path in (journal, file, lock, desk / ".." / desk.name / journal.name):
        before = journal.read_text(), file.exists(), lock.read_text()
        attempt(f"a log at {path.name}", "name another file", "--log", path)
        c.insist(before == (journal.read_text(), file.exists(), lock.read_text()), "a refused log was opened")
    for number, path in enumerate((file, Path(f"{file}.new"))):
        link = desk / f"log-link-{number}"
        link.symlink_to(path.name)
        attempt(f"a link to {path.name}, which is not there yet", "name another file", "--log", link)
        c.insist(file.read_text() == good, "a refused log was opened")

    with ExitStack() as stack:
        guardians(stack, ports, [[QUIET]] * 5)
        with subprocess.Popen([str(a) for a in (operator, "watch", "--sealed", sealed, *kept, "--interval", 0, "--count", 2000)],
                              env={}, cwd=desk, stdout=subprocess.PIPE, text=True) as first:
            try:
                for _ in range(5):
                    c.insist("poll" in first.stdout.readline(), "the first watch ended")
                    attempt("a second watch", "another watch holds")
                c.insist(first.poll() is None, "the first watch ended")
            finally:
                first.kill()
    polls(vault, "refused", [[QUIET]], *kept, expect=0)


def credentials(vault):
    """`--bearers` on a loopback vault: no guardian is given a credential (`OPR-52`). A file with another line than
    the clause names is refused, and the line is not shown."""
    operator, sealed, ports, desk = vault
    held = {index: txid(f"bearer {index}") for index in (0, 3, 4)}
    c.write_private(desk / "bearers", "".join(f"{index} {value}\n" for index, value in held.items()) + "\n")
    with ExitStack() as stack:
        guardians(stack, ports, [[QUIET]] * 5)
        watch(operator, sealed, desk, "--once", "--bearers", desk / "bearers", expect=0)
        given = [Guardian.credentials[port] for port in ports]
    (desk / "bearers").unlink()
    c.insist(given == [None] * 5, "a loopback guardian was given a credential")
    value = held[3]
    for text in (f"0 {value}\n0 {value}\n", f"5 {value}\n", f"03 {value}\n", f"+3 {value}\n", f"3  {value}\n", f"3 {value}\r\n", f" 3 {value}\n", f"3 {value[1:]}\n",
                 f"3 {value[1:]}g\n", f"3 {value.upper()}\n", f" \n3 {value}\n", f"{value}\n", "3\n"):
        c.write_private(desk / "bearers", text)
        run = subprocess.run([operator, "watch", "--sealed", sealed, "--once", "--bearers", desk / "bearers"], env={}, cwd=desk,
                             capture_output=True, text=True, timeout=60)
        (desk / "bearers").unlink()
        c.insist(run.returncode == 1 and "each line is the index of a guardian" in run.stderr and not run.stdout and
                 value[1:] not in run.stderr.lower(), f"a file of credentials was taken: {text!r} {run}")


def check(root, node, operator, inventory):
    vault = (operator, *stage(root, node, operator, inventory))
    for case in (consumed, last_words, explained, agreed, freshness, remembered, interrupted, halfheard, refused, credentials):
        case(vault)
    c.scan_evidence(vault[3], inventory)
    print("watch queues: consumed spends, gaps, the record, agreement, reject bursts, the watch file and its refusals: PASS")
