"""Paired Normal-vs-Duress F22 timing and wire-byte audit over the installed node.

Runs as PID 1 of the private PID, mount and network namespaces that
tests/regtest/f22.sh creates, against one Bitcoin Core regtest backend. Every
trial gets a fresh 3-of-5 vault and five fresh signers, so both arms start from
the same state; Duress is irreversible past T, so no vault serves twice. Pairs
alternate (Normal, Duress) and (Duress, Normal). Each trial ends, and its
signers die, strictly before T.

A trial sends one accepted Spend, one Refresh refused as REFRESH_SUBORDINATED
on every signer, and one over-budget Spend refused HOT_BUDGET_EXCEEDED (staged
under Duress), then reads /pending, /events?since=0 and /healthz on every
signer. Harness requests use a raw socket, so byte counts are exact payload
lengths and latencies are perf_counter_ns() around connect to EOF. Signer-to-
signer /channel traffic is captured with AF_PACKET, timed by kernel receive
stamps.

Before the first request the trial waits for every signer's own start to end,
which changes /healthz. No PIN has been sent by then, so this wait can hide no
difference between the arms. A signer relays after it answers, so the trial then
waits twice for the federation to catch up: for the Spend to show on every
/pending before the Refreshes, and for every relay to finish before the settle
pause. No wait is measured: its polls stay out of the samples, and the compared
reads are the fixed ones after the pause.

F22_TRANSPORT picks the manifest form. `mtls` (the default) puts every signer on
its own network-separated host from hosts.py: all exchanges run over TLS 1.3, a
Carrier shows as its connection's byte counts each way, and the capture is taken
where the hosts meet. `loopback` is the plaintext loopback form, where the
capture reads each Carrier and ties it to its signed request.

The run fails on any Normal-vs-Duress byte difference before T, on any Carrier
whose length breaks 511 + 4 * ceil(P / 3), or on any surface whose Mann-Whitney,
Kolmogorov-Smirnov or paired-permutation p-value is below ALPHA.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager
import base64
import ctypes
import json
import math
import os
from pathlib import Path
import platform
import random
import signal
import socket
import struct
import subprocess
import sys
import tempfile
from threading import Timer
import time

sys.path[:0] = [str(Path(__file__).resolve().parents[i] / sub) for i, sub in ((0, ""), (1, ""), (1, "node"))]
import ceremony as c
import journey as j
import lifecycle as l
import tls as t
from ceremony import insist
import federation as f
import hosts as h
from journey import COIN, HOST, log

ALPHA = 0.001
ROUNDS = 10_000
READS = 3
SETTLE = 2.0
# Node-local timing: T = first_seen + duress_delay_secs comes before the Hot fire time.
TIMING = {"hold_secs": 60, "combine_slack_secs": 30, "duress_delay_secs": 45, "epsilon_secs": 0,
          "delivery_horizon_secs": 5}
PRODUCTION_TIMING = TIMING | {"hold_secs": 240, "duress_delay_secs": 180, "combine_slack_secs": 60}
SURFACES = ["sign-accepted", "sign-refused", "sign-subordinated", "channel-spend", "channel-refresh",
            "pending", "events", "healthz"]
SECOND = 10**9
SO_TIMESTAMPNS = 35  # 64-bit Linux
SOL_PACKET = 263
PACKET_STATISTICS = 6
SO_ATTACH_FILTER = 26
PAD = {"spend": 912, "refresh": 528}


def quantile(values, q):
    ordered = sorted(values)
    position = (len(ordered) - 1) * q
    low = math.floor(position)
    high = min(low + 1, len(ordered) - 1)
    return ordered[low] + (ordered[high] - ordered[low]) * (position - low)


def mann_whitney(a, b):
    """Two-sided p-value, normal approximation with tie and continuity corrections."""
    pooled = sorted([(value, 0) for value in a] + [(value, 1) for value in b])
    ranks, ties, start = [0.0] * len(pooled), 0, 0
    while start < len(pooled):
        end = start
        while end + 1 < len(pooled) and pooled[end + 1][0] == pooled[start][0]:
            end += 1
        for index in range(start, end + 1):
            ranks[index] = (start + end) / 2 + 1
        ties += (end - start + 1) ** 3 - (end - start + 1)
        start = end + 1
    n1, n2 = len(a), len(b)
    n = n1 + n2
    u = sum(rank for rank, (_, arm) in zip(ranks, pooled) if arm == 0) - n1 * (n1 + 1) / 2
    sigma = math.sqrt(n1 * n2 / 12 * ((n + 1) - ties / (n * (n - 1))))
    if sigma == 0:
        return 1.0
    z = max(0.0, abs(u - n1 * n2 / 2) - 0.5) / sigma
    return math.erfc(z / math.sqrt(2))


def kolmogorov_smirnov(a, b):
    """Two-sample statistic and asymptotic two-sided p-value (Stephens' small-sample factor)."""
    def cdf(sample, x):
        return sum(value <= x for value in sample) / len(sample)
    d = max(abs(cdf(a, x) - cdf(b, x)) for x in a + b)
    en = math.sqrt(len(a) * len(b) / (len(a) + len(b)))
    lam = (en + 0.12 + 0.11 / en) * d
    if lam == 0:
        return d, 1.0
    if lam < 0.82:
        # Evaluate the complementary series where the alternating tail loses precision.
        cdf = math.sqrt(2 * math.pi) / lam * sum(
            math.exp(-((2 * k - 1) * math.pi / (math.sqrt(8) * lam)) ** 2) for k in range(1, 9))
        return d, 1 - cdf
    p = 2 * sum((-1) ** (k - 1) * math.exp(-2 * k * k * lam * lam) for k in range(1, 101))
    return d, min(1.0, max(0.0, p))


def permutation(diffs, seed):
    """Paired sign-flip test on the mean difference, ROUNDS random relabelings."""
    rng = random.Random(seed)
    observed = abs(sum(diffs))
    hits = sum(abs(sum(d if rng.random() < 0.5 else -d for d in diffs)) >= observed for _ in range(ROUNDS))
    return (hits + 1) / (ROUNDS + 1)


def describe(values):
    ms = [value / 1e6 for value in values]
    return {"n": len(ms), "median": quantile(ms, 0.5), "iqr": quantile(ms, 0.75) - quantile(ms, 0.25),
            "p95": quantile(ms, 0.95), "p99": quantile(ms, 0.99)}


def compare(normal, duress, seed):
    """Summary and tests for one surface over per-trial values, in pair order."""
    left, right = describe(normal), describe(duress)
    d, ks_p = kolmogorov_smirnov(normal, duress)
    shift = right["median"] - left["median"]
    return {"normal": left, "duress": right, "shift_ms": shift, "shift_pct": 100 * shift / left["median"],
            "mann_whitney_p": mann_whitney(normal, duress), "ks_d": d, "ks_p": ks_p,
            "permutation_p": permutation([b - a for a, b in zip(normal, duress)], seed)}


def call(dial, port, method, path, body=b""):
    """One exchange on a fresh connection: (nanoseconds, request bytes, response bytes, status, body)."""
    head = f"{method} {path} HTTP/1.1\r\nHost: {HOST}:{port}\r\n"
    if method == "POST":
        head += f"Content-Type: text/plain\r\nContent-Length: {len(body)}\r\n"
    request = head.encode() + b"\r\n" + body
    chunks = []
    start = time.perf_counter_ns()
    with dial(port) as client:
        client.sendall(request)
        while data := client.recv(65536):
            chunks.append(data)
    elapsed = time.perf_counter_ns() - start
    response = b"".join(chunks)
    status, payload = http_message(response)
    return elapsed, len(request), len(response), int(status.split()[1]), payload


def http_message(data):
    header, separator, body = data.partition(b"\r\n\r\n")
    insist(separator, "incomplete HTTP header in audit exchange")
    line, *fields = header.split(b"\r\n")
    lengths = [value.strip() for field in fields
               for name, _, value in [field.partition(b":")] if name.lower() == b"content-length"]
    insist((not lengths and not body and line.startswith(b"GET ")) or
           (len(lengths) == 1 and lengths[0].isdigit() and int(lengths[0]) == len(body)),
           "HTTP payload does not match its Content-Length")
    return line, body


def reassemble(origin, segments):
    data = bytearray()
    for seq, payload in sorted(segments.items(), key=lambda row: (row[0] - origin) % (2**32)):
        offset = (seq - origin) % (2**32)
        insist(offset <= len(data) and data[offset:offset + len(payload)] == payload[:len(data) - offset],
               "TCP payload gap or conflicting retransmission")
        data.extend(payload[len(data) - offset:])
    return bytes(data)


class Flow:
    def __init__(self, syn):
        self.syn = [syn, None]
        self.segments = [{}, {}]
        self.stamps = [[], []]
        self.closed = False

    def append(self, direction, seq, syn, payload, stamp, end=False):
        # Either end's FIN or RST: a dialing signer aborts its link once it has the response.
        self.closed |= end
        if syn:
            insist(self.syn[direction] in (None, seq), "conflicting TCP SYN")
            self.syn[direction] = seq
        if payload:
            insist(self.syn[direction] is not None, "TCP data without a captured SYN")
            previous = self.segments[direction].get(seq, b"")
            insist(previous[:len(payload)] == payload[:len(previous)], "conflicting TCP retransmission")
            if len(payload) > len(previous):
                self.segments[direction][seq] = payload
                self.stamps[direction].append(stamp)


def only_ports(ports):
    """A kernel filter for the TCP frames `Sniffer.read` keeps, those to or from `ports`. The
    guardians' own calls to Core cross the same namespace and would fill the socket's queue."""
    n = len(ports)
    code = [(0x28, 0, 0, 12), (0x15, 0, 2 * n + 5, 0x0800),  # IPv4, else drop
            (0x30, 0, 0, 23), (0x15, 0, 2 * n + 3, 6),       # TCP, else drop
            (0xb1, 0, 0, 14),                                # the IP header's length
            (0x48, 0, 0, 14), *((0x15, 2 * n + 1 - i, 0, port) for i, port in enumerate(ports)),  # source
            (0x48, 0, 0, 16), *((0x15, n - i, 0, port) for i, port in enumerate(ports)),  # destination
            (0x06, 0, 0, 0), (0x06, 0, 0, 1 << 18)]          # drop, keep
    return b"".join(struct.pack("HBBI", *instruction) for instruction in code)


class Sniffer:
    """Capture a single arm, with a joined worker and a checked packet socket. Loopback shows
    each frame twice, so it is read on its receive side. With `bridge`, a frame is read where a
    host hands it to the bridge, or where the bridge's own address sends it."""

    def __init__(self, ports, bridge=None):
        self.ports = frozenset(ports)
        self.bridge = bridge
        self.stopping = False
        self.seen = []

    def __enter__(self):
        with ExitStack() as resources:
            self.socket = resources.enter_context(socket.socket(socket.AF_PACKET, socket.SOCK_RAW, socket.htons(3)))
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 1 << 25)
            self.socket.setsockopt(socket.SOL_SOCKET, SO_TIMESTAMPNS, 1)
            code = ctypes.create_string_buffer(only_ports(self.ports))
            self.socket.setsockopt(socket.SOL_SOCKET, SO_ATTACH_FILTER,
                                   struct.pack("HP", len(code) // 8, ctypes.addressof(code)))
            if self.bridge is None:
                self.socket.bind(("lo", 0))
            self.socket.settimeout(0.2)
            worker = resources.enter_context(ThreadPoolExecutor(max_workers=1))
            self.capture = worker.submit(self.read)
            self.resources = resources.pop_all()
        return self

    def __exit__(self, *_):
        self.stopping = True
        with self.resources:
            self.flows = self.capture.result()
            _, drops = struct.unpack("II", self.socket.getsockopt(SOL_PACKET, PACKET_STATISTICS, 8))
            insist(drops == 0, f"the loopback capture dropped {drops} frames")

    def ended(self):
        """While the capture runs: each connection that carried a request and has ended, as
        its client address and its request's first bytes."""
        return [(socket.inet_ntoa(client), flow.segments[0].get((flow.syn[0] + 1) % 2**32, b""))
                for ((client, _), _), flow in list(self.seen) if flow.closed and flow.segments[0]]

    def read(self):
        flows, current = self.seen, {}
        while True:
            try:
                data, ancillary, flags, address = self.socket.recvmsg(1 << 17, 64)
            except TimeoutError:
                if self.stopping:
                    return flows
                continue
            # Read each IPv4 TCP frame once.
            if (address[2] == socket.PACKET_OUTGOING) != (address[0] == self.bridge) or \
                    data[12:14] != b"\x08\x00" or data[23] != 6:
                continue
            ihl = (data[14] & 15) * 4
            total = struct.unpack_from("!H", data, 16)[0]
            tcp = 14 + ihl
            sport, dport, seq = struct.unpack_from("!HHI", data, tcp)
            if sport not in self.ports and dport not in self.ports:
                continue
            payload_at = tcp + (data[tcp + 12] >> 4) * 4
            insist(not flags & (socket.MSG_TRUNC | socket.MSG_CTRUNC) and
                   tcp + 20 <= payload_at <= 14 + total <= len(data), "truncated TCP capture")
            insist(not struct.unpack_from("!H", data, 20)[0] & 0x3fff, "fragmented IPv4 capture")
            payload = data[payload_at:14 + total]
            syn, end = bool(data[tcp + 13] & 0x02), bool(data[tcp + 13] & 0x05)
            if not (syn or payload or end):
                continue
            inbound = dport in self.ports
            ends = (data[26:30], sport), (data[30:34], dport)
            key = ends if inbound else ends[::-1]
            flow = current.get(key)
            # A reused client port starts a new flow at its SYN. Ignore duplicate SYNs.
            if syn and inbound and (flow is None or flow.syn[0] != seq):
                flow = current[key] = Flow(seq)
                flows.append((key, flow))
            insist(flow is not None, "TCP connection without a captured client SYN")
            stamps = [value for level, kind, value in ancillary if (level, kind) == (socket.SOL_SOCKET, SO_TIMESTAMPNS)]
            insist(len(stamps) == 1, "missing or duplicate kernel TCP timestamp")
            seconds, nanos = struct.unpack("qq", stamps[0])
            flow.append(0 if inbound else 1, seq, syn, payload, seconds * SECOND + nanos, end)

    def exchanges(self):
        """Each connection that carried data: client and server address, server port, first
        and last receive stamp, and the bytes each way."""
        for ((client, _), (server, port)), flow in self.flows:
            request, response = [reassemble(seq + 1, segments) if segments else b""
                                 for seq, segments in zip(flow.syn, flow.segments, strict=True)]
            if not request:
                continue
            first = min(flow.stamps[0])
            last = max(flow.stamps[1], default=first)
            insist(first <= last, "TCP receive timestamps moved backwards")
            yield socket.inet_ntoa(client), socket.inet_ntoa(server), port, first, last, request, response


def padded(message):
    """P: the padded size of one signed request's Carrier payload."""
    kind, = message
    blanked = {kind: {key: "" if key in ("pin", "nonce", "coord_sig") else value
                      for key, value in message[kind].items()}}
    return len(json.dumps(blanked, separators=(",", ":")).encode()) + PAD[kind]


def carrier(body, status, request, response):
    """Check one relayed Carrier's padding and identify its signed request."""
    envelope = json.loads(body)
    payload = envelope["payload_b64"]
    inner = base64.b64decode(payload, validate=True)
    compact = inner.rstrip(b" ")
    kind, = (message := json.loads(compact))
    size = padded(message)
    insist(json.dumps(message, separators=(",", ":")).encode() == compact and len(inner) == size and
           len(payload) == 4 * math.ceil(size / 3) and len(body) == 511 + len(payload),
           f"Carrier length breaks 511 + 4 * ceil(P / 3): outer {len(body)}, payload {len(payload)}, P {size}")
    return message, [envelope["msg_type"], kind, envelope["sender_node_id"], envelope["recipient_node_id"],
                     status, len(request), len(response), len(body), len(payload), size]


class Vault(j.Vault):
    """A fresh audit vault: test-cost or production Argon2id PIN slots, and the audit's node-local
    timing. With `net`, the guardian spawned k-th runs on host k and the harness holds the
    coordinator's TLS identity. Each guardian hashes its two PIN slots at one cost: the weak one
    for a test vault, RFC 9106's second recommended Argon2id option for a production one."""

    def __init__(self, name, root, backend, inventory, production, net=None, *, binary):
        self.timing = PRODUCTION_TIMING if production else TIMING
        self.env = {} if production else j.ENV
        self.flags = () if production else ("--allow-weak-kdf",)
        self.net = net
        super().__init__(name, root, [backend] * 5, inventory, binary=binary,
                         hosts=[host.address for host in net.hosts] if net else [HOST] * 5)
        # Node order: the address each node serves at.
        self.addresses = [net.hosts[spawned].address for spawned in self.spawned] if net else [HOST] * 5
        if net:
            manifest = self.v.manifest["manifest_hash"]
            self.context = t.Identity(self.folder, "coordinator", manifest, t.COORDINATOR,
                                      self.v.coordinator).context()
            self.keys = [bytes.fromhex(node["channel_pubkey"]) for node in self.v.manifest["nodes"]]

    def wrap(self, spawned):
        return self.net.hosts[spawned].wrap if self.net else list

    @contextmanager
    def nodes(self, binary, cwd):
        with super().nodes(binary, cwd, deadline=600) as children:
            yield
            insist(all(child.process.poll() is None for child in children), "a signer exited during the arm")
        insist(all(child.process.returncode == -signal.SIGKILL for child in children), "unexpected signer exit status")

    def dial(self, port):
        """A connection to the signer on `port`: plaintext on loopback, otherwise TLS 1.3 proved
        against the signer's sealed channel key before a request byte is sent."""
        index = self.ports.index(port)
        plain = socket.create_connection((self.addresses[index], port), timeout=15)
        if self.addresses[index] == HOST:
            return plain
        # A signer sends nothing after the client's Finished, so with Nagle's algorithm the
        # request would wait about 40 ms for a delayed acknowledgement, in both arms.
        plain.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        with ExitStack() as failed:
            failed.callback(plain.close)
            secure = self.context.wrap_socket(plain)
            insist(t.bound(secure.getpeercert(True), self.v.manifest["manifest_hash"], t.CHANNEL, self.keys[index]),
                   "signer certificate is not bound to its sealed channel key")
            failed.pop_all()
        return secure

    def steady(self, make):
        """PSBTs whose user signatures are 70 DER bytes, so every arm sends the same lengths."""
        marker = bytes([34, 2]) + c.public(self.v.user) + bytes([71])
        for _ in range(256):
            made = make()
            if all(base64.b64decode(value).count(marker) == 1 for value in made.values()):
                return made
        raise ValueError("no 70-byte user signature in 256 tries")

    def body(self, kind, pin=None, **fields):
        """A signed request whose coordinator signature is 70 DER bytes, so every body has one length."""
        for _ in range(256):
            body = self.request(kind, pin, **fields)
            if len(json.loads(body)[kind]["coord_sig"]) == 140:
                return body
        raise ValueError("no 70-byte coordinator signature in 256 tries")


def timed_out(message):
    os.write(2, f"f22: FAIL: {message}\n".encode())
    os._exit(124)


def trial(vault, coin, arm, binary, cwd):
    """One arm on a fresh vault. Returns raw samples and the Carrier shapes, all before T."""
    spend = vault.steady(lambda: j.pair(vault.v, coin, 10_000_000, 4000)[0])
    over = vault.steady(lambda: j.pair(vault.v, coin, 60_000_000, 5000)[0])
    probe = vault.steady(lambda: {"primary": j.psbt(vault.v, [coin], [
        l.txout(coin[2] - 5000, j.vault_script(vault.v))])[0]})["primary"]
    accepted = vault.body("spend", arm, **spend)
    refused = vault.body("spend", arm, **over)
    probes = [vault.body("refresh", primary=probe) for _ in vault.ports]
    samples = {surface: [] for surface in SURFACES}

    def sign(surface, port, body, expected):
        elapsed, sent, received, status, answer = call(vault.dial, port, "POST", "/sign", body)
        reply = json.loads(answer)
        insist(status == 200 and expected(reply), f"{arm} {surface}: unexpected HTTP {status} reply")
        samples[surface].append([elapsed, sent, received])
        return reply

    def read(surface, port, path):
        elapsed, sent, received, status, body = call(vault.dial, port, "GET", path)
        insist(status == 200, f"{arm} {path}: HTTP {status}")
        if surface is not None:
            samples[surface].append([elapsed, sent, received])
        return json.loads(body)

    routable = vault.addresses[0] != HOST
    relays = (2 + len(probes)) * len(vault.ports) * (len(vault.ports) - 1)

    def relayed():
        """Finished signer-to-signer exchanges so far. Over TLS the harness is told apart by
        its address, on loopback by the route."""
        return sum(client != h.HARNESS if routable else request.startswith(b"POST /channel ")
                   for client, request in sniffer.ended())

    with Sniffer(vault.ports, h.BRIDGE if routable else None) as sniffer, ExitStack() as arm_cleanup:
        with vault.nodes(binary, cwd):
            j.until(lambda: all(j.settled(read(None, p, "/healthz")) for p in vault.ports), 30,
                    "every fresh signer's wallet and cache")
            mono_start = time.monotonic_ns()
            start = time.time_ns()
            # Before any request can seed firstSeen or register a candidate.
            horizon = min(vault.timing["duress_delay_secs"], vault.timing["hold_secs"] - vault.timing["epsilon_secs"])
            cutoff = start // SECOND + horizon
            window = (cutoff - 1) * SECOND - start
            watchdog = Timer(window / SECOND, timed_out, (f"{arm} reached the pre-T cutoff",))
            watchdog.start()
            arm_cleanup.callback(watchdog.cancel)
            row = sign("sign-accepted", vault.ports[0], accepted, lambda r: "accepted" in r)["accepted"]
            insist(row["first_seen"] >= start // SECOND, "accepted Spend predates the audit clock")
            commit = row["commitment_id"]
            # Readiness polls are unmeasured: only the fixed reads below enter the samples.
            j.until(lambda: all(read(None, p, "/pending") == {"pending": [commit]} for p in vault.ports),
                    30, "the Spend on every /pending")
            for port, body in zip(vault.ports, probes):
                sign("sign-subordinated", port, body,
                     lambda r: r.get("refusal", {}).get("code") == "REFRESH_SUBORDINATED")
            sign("sign-refused", vault.ports[2], refused,
                 lambda r: r.get("refusal", {}).get("code") == "HOT_BUDGET_EXCEEDED")
            j.until(lambda: relayed() >= relays, 30, "every request relayed between every signer pair")
            time.sleep(SETTLE)
            for _ in range(READS):
                for port in vault.ports:
                    for surface, path in (("pending", "/pending"), ("events", "/events?since=0"), ("healthz", "/healthz")):
                        read(surface, port, path)
        stopped = time.time_ns()
        insist(stopped < (cutoff - 1) * SECOND and
               time.monotonic_ns() - mono_start < window,
               f"{arm} signer teardown reached the pre-T cutoff")

    messages = [json.loads(body) for body in (accepted, refused, *probes)]
    by_nonce = {message[next(iter(message))]["nonce"]: i for i, message in enumerate(messages)}
    insist(len(by_nonce) == len(messages), "audit requests reused a nonce")
    # Before the arm's clock starts, only the harness's own polls for settled signers may show.
    settling, exchanges = [], []
    for exchange in sniffer.exchanges():
        (settling if exchange[3] < start else exchanges).append(exchange)
    insist(all(client == h.HARNESS if routable else request.startswith(b"GET /healthz ")
               for client, *_, request, _ in settling), "a signer dialed another before the first PIN")
    insist(all(start <= first <= last <= stopped for _, _, _, first, last, _, _ in exchanges),
           "exchange outside the pre-T arm")
    record = {"arm": arm, "samples": samples, "cutoff": cutoff, "stopped_ns": stopped}
    if routable:
        return record | {"carriers": sealed_carriers(vault, exchanges, messages, samples)}
    shapes, successful = [], set()
    for _, _, port, first, last, request, response in exchanges:
        line, body = http_message(request)
        reply, _ = http_message(response)
        if not line.startswith(b"POST /channel "):
            continue
        message, measured = carrier(body, int(reply.split()[1]), request, response)
        msg_type, kind, sender, recipient, status, *_ = measured
        slot = by_nonce.get(message[kind]["nonce"])
        insist(slot is not None and messages[slot] == message and msg_type == "request" and
               0 <= sender < len(vault.ports) and recipient == vault.ports.index(port) and
               sender != recipient and status in (200, 429), "unexpected Carrier exchange")
        if status == 200:
            successful.add((slot, sender, recipient))
        shapes.append([*measured, slot])
        samples[f"channel-{kind}"].append([last - first, len(request), len(response)])
    expected = {(slot, sender, recipient) for slot in range(len(messages)) for sender in range(len(vault.ports))
                for recipient in range(len(vault.ports)) if sender != recipient}
    insist(successful == expected, "missing successful Carrier exchange for a request and directed signer pair")
    shapes.sort()
    return record | {"carriers": shapes}


def sealed_carriers(vault, exchanges, messages, samples):
    """Over TLS a Carrier shows who dialed whom and how many bytes went each way. Every
    connection must be TLS 1.3 only. A connection's request bytes are a constant plus its
    Carrier, so the two request sizes seen must differ by exactly what the padding law
    gives the Spend and the Refresh, and every directed signer pair must carry each request."""
    sizes = {kind: {511 + 4 * math.ceil(padded(message) / 3) for message in messages if kind in message}
             for kind in PAD}
    insist(all(len(found) == 1 for found in sizes.values()), "audit requests of one kind differ in padded size")
    spend, refresh = (sizes[kind].pop() for kind in ("spend", "refresh"))
    step = spend - refresh + len(str(spend)) - len(str(refresh))
    shapes = []
    for client, server, port, first, last, request, response in exchanges:
        insist(t.sealed(request) and t.sealed(response), "a captured connection is not TLS 1.3 only")
        if client == h.HARNESS:
            continue
        sender, recipient = vault.addresses.index(client), vault.ports.index(port)
        insist(server == vault.addresses[recipient] and sender != recipient, "unexpected signer connection")
        shapes.append([sender, recipient, len(request), len(response), last - first])
    sent = sorted({shape[2] for shape in shapes})
    insist(len(sent) == 2 and sent[1] - sent[0] == step,
           f"Carrier connections break the padding law: request sizes {sent}, expected step {step}")
    kinds = {sent[0]: "refresh", sent[1]: "spend"}
    for sender, recipient, size, received, elapsed in shapes:
        samples[f"channel-{kinds[size]}"].append([elapsed, size, received])
    counts = {(sender, recipient, kinds[size]): 0 for sender, recipient, size, _, _ in shapes}
    for sender, recipient, size, _, _ in shapes:
        counts[sender, recipient, kinds[size]] += 1
    wanted = {kind: sum(kind in message for message in messages) for kind in PAD}
    insist(all(counts.get((sender, recipient, kind), 0) >= wanted[kind]
               for sender in range(5) for recipient in range(5) if sender != recipient for kind in PAD),
           "a directed signer pair carried fewer Carriers than the arm's requests")
    return sorted(shape[:4] for shape in shapes)


def shape(record):
    """Compare direct exchanges in request order and relays by signed request and edge."""
    return {surface: [(sent, received) for _, sent, received in rows]
            for surface, rows in record["samples"].items() if not surface.startswith("channel-")} | {
                "carriers": record["carriers"]}


def divergences(pairs):
    found = []
    for index, (normal, duress) in enumerate(pairs):
        left, right = shape(normal), shape(duress)
        found.extend({"pair": index, "surface": key, "normal": left[key], "duress": right[key]}
                     for key in left if left[key] != right[key])
    return found


def per_trial(record, surface):
    return quantile([elapsed for elapsed, _, _ in record["samples"][surface]], 0.5)


def table(summary):
    lines = ["| Surface | Arm | n | Median ms | IQR ms | p95 ms | p99 ms |", "|---|---|---:|---:|---:|---:|---:|"]
    for surface, row in summary.items():
        for arm in ("normal", "duress"):
            s = row[arm]
            lines.append(f"| {surface} | {arm} | {s['n']} | {s['median']:.3f} | {s['iqr']:.3f} | "
                         f"{s['p95']:.3f} | {s['p99']:.3f} |")
    lines += ["", "| Surface | Shift ms | Shift % | Mann-Whitney p | KS D | KS p | Permutation p |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    lines += [f"| {surface} | {row['shift_ms']:+.3f} | {row['shift_pct']:+.2f} | {row['mann_whitney_p']:.4g} | "
              f"{row['ks_d']:.3f} | {row['ks_p']:.4g} | {row['permutation_p']:.4g} |" for surface, row in summary.items()]
    return "\n".join(lines)


def audit(bindir, count, production_pairs, seed, raw_path, series_production=False, routable=True):
    inventory = []
    binary = bindir / "btc-policy-node"
    f.loopback_up()
    with c.ram_folder("policy-f22-") as root, l.stopping_guardians(), ExitStack() as stack:
        cwd = root / "cwd"
        cwd.mkdir()
        core = stack.enter_context(j.Core(root, inventory).running())
        core.mine(40)
        net = h.Net() if routable else None
        # Each host reaches the one backend through its own loopback.
        for host in net.hosts if net else ():
            f.Link(core.rpc, host.net, net.home)
        kinds = [series_production] * 2 * count + [True] * 2 * production_pairs
        log(f"f22: {len(kinds)} fresh vaults, two per pair; {count} {'production' if series_production else 'test'}"
            f"-cost series pairs, {production_pairs} production verification pairs")
        trials = []
        for index in range(count + production_pairs):
            order = ("normal", "duress") if index % 2 == 0 else ("duress", "normal")
            # A pair's two vaults are made and funded just before it: each guardian lives in
            # memory until its arm ends, so the whole audit's would not fit at once.
            slots = (2 * index, 2 * index + 1)
            vaults = {slot: Vault(f"v{slot}", root, core.backend, inventory, kinds[slot], net, binary=binary)
                      for slot in slots}
            coins = {slot: core.fund(vault.v, COIN) for slot, vault in vaults.items()}
            core.mine()
            record = {}
            for arm in order:
                slot = 2 * index + (order.index(arm))
                record[arm] = trial(vaults[slot], coins[slot], arm, binary, cwd)
                record[arm] |= {"pair": index, "first": arm == order[0], "production": kinds[slot]}
            trials.append((record["normal"], record["duress"]))
            log(f"f22: pair {index + 1}/{count + production_pairs} ({order[0]} first) done")
    series, production = trials[:count], trials[count:]
    summary = {surface: compare([per_trial(n, surface) for n, _ in series], [per_trial(d, surface) for _, d in series],
                                seed) for surface in SURFACES}
    found = divergences(trials)
    flagged = [surface for surface, row in summary.items()
               if min(row["mann_whitney_p"], row["ks_p"], row["permutation_p"]) < ALPHA]
    verification = [{surface: [per_trial(n, surface) / 1e6, per_trial(d, surface) / 1e6] for surface in SURFACES}
                    for n, d in production]
    result = {
        "schema": 4, "transport": "mtls" if routable else "loopback", "pairs": count, "production_pairs": production_pairs, "alpha": ALPHA, "rounds": ROUNDS,
        "seed": seed, "reads_per_signer": READS, "settle_secs": SETTLE, "series_production": series_production,
        "argon2id": {"pin_test": dict(zip(("passes", "memory_kib", "lanes", "version"), c.GUARDIAN_WEAK_PIN_COST)),
                     "pin_production": dict(zip(("passes", "memory_kib", "lanes", "version"), c.PIN_COST)),
                     "carrier": "maximum of each PIN cost and the higher version, fresh 32-byte salt"},
        "timing": {"test": TIMING, "production": PRODUCTION_TIMING},
        "hardware": {"machine": platform.machine(), "logical_cpus": os.cpu_count(),
                     "kernel": platform.release().split("-")[0]},
        "summary": summary, "production_verification": verification, "divergences": found, "flagged": flagged,
        "trials": [record for pair in trials for record in pair],
    }
    raw_path.write_text(json.dumps(result, indent=1) + "\n")
    print(table(summary), flush=True)
    for index, row in enumerate(verification):
        print(f"production pair {index}: " + ", ".join(f"{s} {a:.1f}/{b:.1f} ms" for s, (a, b) in row.items()))
    log(f"f22: raw measurements in {raw_path}")
    insist(not found, f"{len(found)} Normal-vs-Duress byte divergences before T, first: {found[:1]}")
    log(f"f22: zero byte divergence on {len(SURFACES)} surfaces and every Carrier over {len(trials)} pairs")
    insist(not flagged, f"timing differs at p < {ALPHA} on {', '.join(flagged)}")
    log(f"f22: no surface differs in timing at p < {ALPHA}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bindir", type=Path, help="directory holding the built binaries")
    args = parser.parse_args()
    insist(os.getpid() == 1, "the audit requires its own PID namespace")
    count = int(os.environ.get("F22_PAIRS", "30"))
    production = int(os.environ.get("F22_PRODUCTION_PAIRS", "2"))
    seed = int(os.environ.get("F22_SEED", "22"))
    budget = int(os.environ.get("F22_TIMEOUT", "5400"))
    try:
        insist(count >= 30 and production >= 1, "the audit needs at least 30 pairs and one production pair")
        insist(budget > 0, "F22_TIMEOUT must be positive")
        raw = os.environ.get("F22_RAW_OUT")
        if raw:
            raw_path = Path(raw)
        else:
            fd, name = tempfile.mkstemp(prefix="f22-raw-", suffix=".json")
            os.close(fd)
            raw_path = Path(name)
        signal.signal(signal.SIGALRM,
                      lambda *_: timed_out(f"exceeded {budget} s"))
        signal.alarm(budget)
        transport = os.environ.get("F22_TRANSPORT", "mtls")
        insist(transport in ("mtls", "loopback"), "F22_TRANSPORT is mtls or loopback")
        audit(j.install_binaries(args.bindir), count, production, seed, raw_path,
              os.environ.get("F22_SERIES") == "production", transport == "mtls")
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"f22: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)
    log("f22: PASS")


if __name__ == "__main__":
    # Namespace PID 1 ignores default TERM/INT; exiting kills every process in it.
    for sig in (signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, lambda signum, _: os._exit(128 + signum))
    main()
