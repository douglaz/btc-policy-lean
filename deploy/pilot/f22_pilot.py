"""Drill 11: the F22 check across the pilot VMs, and the wire scan for PIN markers.

Each trial seals a fresh vault, starts its five guardians on the five VMs and sends one spend
under the Normal or the Duress PIN; pairs alternate the order of the arms. The desk captures
lan0 with tcpdump in the desk namespace: the switch is a hub, so every frame between two
guardians crosses the desk's port. A trial ends, and its guardians die, before T.

Per trial it records the coordinator's round trip for the accepted spend and the TCP payload
bytes of every guardian-to-guardian link on the vault's port, keyed by node ids so trials on
different VMs compare. A link's bytes count each sequence range once, so a retransmission does
not count twice. In a mixed federation the two guardian programs frame their messages in different
lengths, so the second arm's guardians draw keys until each node runs the program it ran in the
first. The check fails on any byte difference between the arms of a pair, on any
Mann-Whitney, Kolmogorov-Smirnov or paired-permutation p-value below 0.001 for the round
trip, and on any capture that holds a PIN, as text or as hex.

The pilot runs few pairs (F22_PILOT_PAIRS, default 4): it shows the cross-VM path, and
tests/regtest/f22.sh remains the statistical audit.
"""
import base64
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(REPO / "tests/regtest"), str(REPO / "tests"), str(REPO / "tests/node")]
import f22_audit as audit_stats  # noqa: E402
import ceremony as c  # noqa: E402
import journey as j  # noqa: E402
import lifecycle as l  # noqa: E402
from ceremony import insist  # noqa: E402
from journey import until  # noqa: E402

GUARDIANS = "10.77.0.1"
TIMED_PAIRS = 30


def packets(path):
    """(source, destination, source port, destination port, sequence, payload) of each IPv4 TCP
    segment in a classic pcap file of Ethernet frames."""
    data = path.read_bytes()
    insist(len(data) >= 24 and data[:4] in (b"\xd4\xc3\xb2\xa1", b"\x4d\x3c\xb2\xa1"), f"{path} is not a pcap file")
    insist(struct.unpack_from("<I", data, 20)[0] == 1, "expected Ethernet capture")
    at = 24
    while at < len(data):
        insist(at + 16 <= len(data), "truncated pcap packet header")
        length, original = struct.unpack_from("<II", data, at + 8)
        insist(length == original and at + 16 + length <= len(data), "truncated pcap frame")
        frame = data[at + 16:at + 16 + length]
        at += 16 + length
        if len(frame) < 34 or frame[12:14] != b"\x08\x00" or frame[23] != 6:
            continue
        header = (frame[14] & 0x0F) * 4
        total = struct.unpack_from(">H", frame, 16)[0]
        tcp = frame[14 + header:14 + total]
        if len(tcp) < 20:
            continue
        offset = (tcp[12] >> 4) * 4
        source, destination = ".".join(map(str, frame[26:30])), ".".join(map(str, frame[30:34]))
        sport, dport, sequence = struct.unpack_from(">HHI", tcp, 0)
        yield source, destination, sport, dport, sequence, tcp[offset:]


def streams(path):
    """Contiguous bytes per direction of a TCP connection, with retransmissions removed."""
    flows = {}
    for source, destination, sport, dport, sequence, payload in packets(path):
        if payload:
            flows.setdefault((source, destination, sport, dport), []).append((sequence, payload))
    for flow, segments in flows.items():
        origin = segments[0][0]
        ordered = sorted(((seq - origin + 2**31) % 2**32 - 2**31, payload) for seq, payload in segments)
        start = ordered[0][0]
        data = bytearray()
        for seq, payload in ordered:
            end = start + len(data)
            if seq > end:
                yield flow, data
                start, end, data = seq, seq, bytearray()
            data.extend(payload[end - seq:])
        yield flow, data


def link_bytes(path, vault):
    """Payload bytes per (from node, to node) on the vault's port, each sequence range once."""
    node_of = {f"{GUARDIANS}{vm}": node for node, vm in enumerate(vault.vms)}
    links = {}
    for (source, destination, sport, dport), data in streams(path):
        if source in node_of and destination in node_of and vault.port in (sport, dport):
            link = (node_of[source], node_of[destination])
            links[link] = links.get(link, 0) + len(data)
    return links


def repeated_connections(path, vault):
    """How many connections each link opened to the vault's port, where it opened more than one. A guardian
    that lost a reply sends again on a new connection, and that adds bytes to its link."""
    node_of = {f"{GUARDIANS}{vm}": node for node, vm in enumerate(vault.vms)}
    links = {}
    for source, destination, sport, dport, _, _ in packets(path):
        if source in node_of and destination in node_of and dport == vault.port:
            links.setdefault((node_of[source], node_of[destination]), set()).add(sport)
    return {link: len(ports) for link, ports in sorted(links.items()) if len(ports) > 1}


def pin_markers(pins, buffers):
    markers = {pin: (pin, pin.hex().encode(), pin.hex().upper().encode(), base64.b64encode(pin)) for pin in pins}
    return {pin for data in buffers for pin, forms in markers.items() if any(form in data for form in forms)}


def trial(pilot, chain, Vault, name, arm, programs):
    vault = Vault(pilot, chain, name, programs=programs)
    vault.fund(pilot.unit)
    chain.mine()
    vault.start()
    capture = pilot.desk / f"{name}.pcap"
    sniffer = subprocess.Popen([str(pilot.tools / "tcpdump"), "-i", "desk0", "-U", "-n", "-s", "0", "-w",
                                str(capture), "tcp", "and", "port", str(vault.port)],
                               env=pilot.env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    pilot.pid_file(f"tcpdump.{name}", sniffer)
    try:
        until(lambda: capture.exists() and capture.stat().st_size >= 24, 10, "tcpdump to start")
        planned, lengths = steady(vault)
        started = time.perf_counter_ns()
        reply, _, _ = vault.spend("spend", pilot.unit // 10, vault.pins[0 if arm == "normal" else 1], planned=planned)
        round_trip = time.perf_counter_ns() - started
        insist(reply.startswith("node 0 accepted"), f"F22 {arm} spend: {reply}")
        vault.everywhere()
        # The relay settles well inside T; the guardians die before it.
        time.sleep(3)
        insist(time.perf_counter_ns() - started < vault.policy["duress_delay_secs"] * 1e9,
               "the trial reached T before it ended")
    finally:
        sniffer.terminate()
        _, capture_stats = sniffer.communicate(timeout=30)
        pilot.drop_pid(f"tcpdump.{name}")
        vault.stop()
    insist(sniffer.returncode == 0 and re.search(rb"(?m)^0 packets dropped by kernel$", capture_stats),
           "tcpdump failed or dropped packets")
    leaked = pin_markers(vault.pins, [capture.read_bytes(), *(data for _, data in streams(capture))])
    return {"round_trip": round_trip, "links": link_bytes(capture, vault),
            "repeated": repeated_connections(capture, vault), "leaked": len(leaked), "psbt": lengths,
            "programs": vault.programs}


def steady(vault):
    """A plan whose user signatures are 70 DER bytes. Relays pad the PIN, nonce and coordinator signature but
    carry the PSBTs as they are, so this gives both arms of a pair one length on every link. The lengths are
    those of the PSBTs on the wire, without the previous transactions."""
    planned = vault.plan("plan", vault.pilot.unit // 10)
    return planned, tuple(shortened(vault.user_scalar, planned[0] / name) for name in ("hot.psbt", "escape.psbt"))


def shortened(user, path):
    """Signs the one input of a planned file again until its signature has 70 DER bytes."""
    raw = base64.b64decode(path.read_text())
    top, inputs, _ = j.psbt_maps(path.read_text())
    insist(len(inputs) == 1, "a planned transaction has more than one input")
    tx, row = top[b"\0"], inputs[0]
    point, sequence, old = tx[5:41], tx[42:46], row[b"\2" + c.public(user)]
    digest = l.hash256(tx[:4] + l.hash256(point) + l.hash256(sequence) + point + l.blob(row[b"\5"]) + row[b"\1"][:8] +
                       sequence + l.hash256(tx[47:-4]) + tx[-4:] + l.le(1, 4))
    while len(new := l.low_s(user, digest)) != 70:
        pass
    raw = raw.replace(l.blob(old), l.blob(new + b"\1"))
    path.write_text(base64.b64encode(raw).decode() + "\n")
    return len(raw) - len(b"\1\0" + l.blob(row[b"\0"]))


def timing(pairs, stats):
    """What the round trips of a run prove. With a few pairs no gap of any size is improbable enough for the
    tests: four pairs of one direction alone have a permutation p of 1/8."""
    medians = f"round-trip medians {stats['normal']['median']:.1f} and {stats['duress']['median']:.1f} ms"
    if pairs < TIMED_PAIRS:
        return f"timing NOT TESTED, {TIMED_PAIRS} pairs are the fewest that can show a gap; {medians}"
    return (f"timing tested: {medians}, Mann-Whitney p {stats['mann_whitney_p']:.3f}, KS p {stats['ks_p']:.3f}, "
            f"permutation p {stats['permutation_p']:.3f}")


def audit(pilot, chain, Vault):
    pairs = int(os.environ.get("F22_PILOT_PAIRS", "4"))
    insist(pairs >= 2, "F22_PILOT_PAIRS must be at least 2")
    normal, duress, differences, leaks = [], [], [], 0
    for pair in range(pairs):
        arms = ("normal", "duress") if pair % 2 == 0 else ("duress", "normal")
        first = trial(pilot, chain, Vault, f"f22-{pair}-{arms[0]}", arms[0], None)
        second = trial(pilot, chain, Vault, f"f22-{pair}-{arms[1]}", arms[1], first["programs"])
        results = dict(zip(arms, (first, second)))
        normal.append(results["normal"]["round_trip"])
        duress.append(results["duress"]["round_trip"])
        leaks += results["normal"]["leaked"] + results["duress"]["leaked"]
        if results["normal"]["links"] != results["duress"]["links"]:
            repeated = "; ".join(f"{arm} repeated connections (link: count): {results[arm]['repeated'] or 'none'}"
                                 for arm in ("normal", "duress"))
            differences.append((pair, results["normal"]["links"], results["duress"]["links"], repeated))
        insist(results["normal"]["psbt"] == results["duress"]["psbt"], "paired PSBT lengths differ")
        insist({node for link in results["normal"]["links"] for node in link} == set(range(5)),
               "the capture does not cover all five guardians")
    stats = audit_stats.compare(normal, duress, 22)
    flagged = [name for name in ("mann_whitney_p", "ks_p", "permutation_p") if stats[name] < audit_stats.ALPHA]
    insist(leaks == 0, f"{leaks} PIN marker(s) found in captures")
    insist(not differences, f"guardian-to-guardian bytes differ between the arms: {differences}")
    insist(pairs < TIMED_PAIRS or not flagged, f"the round trip separates the arms: {flagged} {stats}")
    pilot.step("f22-wire", f"{pairs} Normal/Duress pairs across the five VMs: paired serialized PSBT lengths match; "
               f"guardian-to-guardian bytes equal per "
               f"link in every pair; no PIN in any capture; {timing(pairs, stats)}")
