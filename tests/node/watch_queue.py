"""What `btc-policy-operator watch` consumes from the guardians' alert queues, and what it remembers of it.

The scripted guardians of `watch.py` answer `/events` with one queue per poll (`OPR-87`, `CNF-179`)."""

from contextlib import ExitStack
import hashlib
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
from watch import answer, guardians, raises, recovery, records, stage, stale, watch

DOWN, SPENT, MOVED, GAP, BURST = ("GUARDIAN_UNREACHABLE_OR_STALE", "RECOVERY_PATH_SPEND", "UNRECOGNIZED_SPEND", "EVENT_GAP",
                                  "CHANNEL_FRESHNESS_REJECT_BURST")
QUIET = answer()


def txid(name):
    return hashlib.sha256(str(name).encode()).hexdigest()


def moved(name):
    return recovery(txid(name), MOVED)


def polls(vault, name, scripts, *args, expect=3):
    """One run over these queues; what it told of the events, as (class, state, guardian, level) for each poll."""
    operator, sealed, ports, desk = vault
    log = desk / f"{name}.jsonl"
    with ExitStack() as stack:
        guardians(stack, ports, [*scripts, *([[QUIET]] * (5 - len(scripts)))], synchronized=True)
        printed = watch(operator, sealed, desk, "--count", max(map(len, scripts)), "--interval", 0, "--log", log, *args,
                        expect=expect)
    told = [[]]
    rows = iter(raises(log, DOWN, SPENT, MOVED, GAP, BURST))
    for line in printed.splitlines():
        if line.startswith("watch: poll "):
            told.append([])
        elif line.startswith("{"):
            row = next(rows, None)
            told[-1].append((row[0], row[1], int(row[2].split()[1]), row[3]))
    c.insist(next(rows, None) is None, f"{name}: the log and the output differ")
    chosen = [value for script in scripts for step in script for event in step["alerts"] or ()
              for value in (event.get("spend_txid"), event.get("skew_secs")) if value]
    c.insist(not any(str(value) in printed for value in chosen), f"watch repeated what a guardian chose: {printed[-900:]}")
    return told[:-1], printed


def expected(name, told, *polls):
    for number, (got, wanted) in enumerate(zip(told, polls, strict=True), 1):
        c.insist(got == list(wanted), f"{name}, poll {number}: {got}, not {list(wanted)}")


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
    expected("queue", told, [], [(SPENT, "raised", 0, alone), (MOVED, "raised", 0, alone)], [], [],
             [(GAP, "raised", 0, "alerts dropped")], [], [(MOVED, "raised", 0, alone)], [(MOVED, "raised", 0, alone)], [],
             unread[:1], [], unread[1:], [(GAP, "raised", 0, "cursor went back")], [(SPENT, "raised", 0, alone)])
    c.insist("poll 10: 5 of 5 guardians can sign, 1 alert(s) active" in printed, "an unread queue cost a signer")


def explained(vault):
    """The record explains a spend by its transaction id, also one written while the poll runs, and never a Recovery."""
    fresh = vault[3] / "explained"
    fresh.write_text("")
    own = answer(pending=[txid("own")], submits=fresh, alerts=[moved("own")])
    told, _ = polls(vault, "explained", [[own, own], [QUIET, answer(alerts=[recovery(txid("own"))])]], "--journal", fresh)
    expected("explained", told, [], [(SPENT, "raised", 1, "reported by 1 of 5")])


def agreed(vault):
    """The level says how many guardians report the same spend."""
    def step(*names):
        return answer(alerts=[moved(name) for name in names])

    told, _ = polls(vault, "agreed", [[step("s"), step("s", node), step("s", node, "v", *(["w"] if node == 0 else []))]
                                      for node in range(3)])
    expected("agreed", told, [(MOVED, "raised", node, "reported by 3 of 5") for node in range(3)],
             [(MOVED, "raised", node, "reported by 1 of 5") for node in range(3)],
             [(MOVED, "raised", node, "reported by 1 to 3 of 5" if node == 0 else "reported by 3 of 5") for node in range(3)])


def freshness(vault):
    """The first count of a run and the first after a pause are a baseline; the rises of all peers add up."""
    def step(*counts, **more):
        return answer(alerts=[stale(peer, count) for peer, count in enumerate(counts)], **more)

    told, _ = polls(vault, "freshness", [
        [step(0, 40), step(0, 43), step(0, 43)], [step(5, 0, 5), step(7, 0, 7), step(7, 0, 7)],
        [step(0, 40), step(0, 40), step(0, 43, delay=3)], [step(10), step(12), step(12)]], "--burst-secs", 2)
    expected("freshness", told, [], [(BURST, "raised", node, "burst") for node in (0, 1)],
             [(BURST, "cleared", node, "burst") for node in (0, 1)])


def check(root, node, operator, inventory):
    vault = (operator, *stage(root, node, operator, inventory))
    for case in (consumed, explained, agreed, freshness):
        case(vault)
    c.scan_evidence(vault[3], inventory)
    print("watch queues: consumed spends, gaps, the record, agreement and reject bursts: PASS")
