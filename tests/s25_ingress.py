"""Signed revision-5 ingress fixtures, loopback requests, and heap inspection."""

import base64
import fcntl
import http.client
import json
import os
from pathlib import Path
import select
import selectors
import socket
import struct
import subprocess
import sys
import termios
import threading
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests"))
from revision_five import compact, framed, low_s_sign, c
from heap import boxed, scan
from escape_operator import Operator, mac

WALLET = bytes([0x77]) * 32
MANIFEST = bytes([0x88]) * 32
PIN_NORMAL = b"fixture-normal-7h5k-dv40-h76e-n9x2"
PIN_DURESS = b"fixture-duress-4sm1-snr5-9mhc-w91q"
PIN_INVALID = b"fixture-invalid-k8f5-817s-p8mn-061j"
UNKNOWN_FIELD = b"fixture-unknown-psbt-value-5cfo3zwdrqg5zzb42p31"


def encode_field(key, value):
    return bytes([len(key)]) + key + bytes([len(value)]) + value


def member_bytes(outputs, value=10000, coin=0x11):
    version, locktime = struct.pack("<I", 2), bytes(4)
    point = bytes([coin]) * 32 + bytes(4)
    sequence = struct.pack("<I", 0xfffffffd)
    result = b"".join(struct.pack("<QB", amount, 1) + bytes([script]) for script, amount in outputs)
    tx = version + b"\1" + point + b"\0" + sequence + bytes([len(outputs)]) + result + locktime
    double = lambda data: c.sha256(c.sha256(data))
    digest = double(version + double(point) + double(sequence) + point + b"\1\x51" +
                    struct.pack("<Q", value) + sequence + double(result) + locktime + b"\1\0\0\0")
    return tx, point, sequence, digest


# SPN-8: input fields a member may not carry, and the one witness script it may.
WITNESS_FIELDS = {"script-empty": (5, b""), "script-other": (5, b"\x52"), "script-longer": (5, b"\x51\x51"),
                  "scriptsig-empty": (7, b""), "scriptsig": (7, b"\1\x51"),
                  "scriptwitness-empty": (8, b""), "scriptwitness": (8, b"\1\1\x51")}
# SPN-8: malformed derivation fields of an output, each a key and a value.
POINT = c.public((1).to_bytes(32, "big"))
OUTPUT_FIELDS = {"key-65": (b"\4" + POINT[1:] * 2, bytes(4)), "no-point": (b"\2" + b"\xff" * 32, bytes(4)),
                 "value-3": (POINT, bytes(3)), "value-5": (POINT, bytes(5))}

# WIR-5: the lengths of an input map, and the type of a field, that can be a longer CompactSize than they need.
LENGTHS = ("key", "type", "value", "end", "script")


def psbt(outputs, extra=UNKNOWN_FIELD, field=None, valued=True, coin=0x11, derivation=None, longer=None):
    """Without `valued` the input states no `witness_utxo`, and its signature is one over no value. The length
    that `longer` names, of the `witness_utxo` or the map's end, is a CompactSize of three bytes."""
    tx, _, _, digest = member_bytes(outputs, 10000 if valued else 0, coin)
    user = c.public((1).to_bytes(32, "big"))
    sig = bytes.fromhex(low_s_sign((1).to_bytes(32, "big"), digest)) + b"\1"
    size = lambda name, n: b"\xfd" + struct.pack("<H", n) if name == longer else bytes([n])
    utxo = struct.pack("<Q", 10000) + size("script", 1) + b"\x51"
    kind = size("type", 1)
    return base64.b64encode(b"psbt\xff" + encode_field(b"\0", tx) + encode_field(b"\xfc", extra) + b"\0" +
                            (size("key", len(kind)) + kind + size("value", len(utxo)) + utxo if valued else b"") +
                            encode_field(b"\2" + user, sig) +
                            (encode_field(bytes([field[0]]), field[1]) if field else b"") +
                            size("end", 0) + (encode_field(b"\2" + derivation[0], derivation[1]) if derivation else b"") +
                            bytes(len(outputs))).decode()


def alternate_signature(digest):
    # Distinct, deterministic nonce for a synthetic coordinator key.
    nonce = 19
    r = int.from_bytes(c.public(nonce.to_bytes(32, "big"))[1:], "big") % c.ORDER
    s = (int.from_bytes(digest, "big") + r * 8) * pow(nonce, -1, c.ORDER) % c.ORDER
    return c.utils.encode_dss_signature(r, min(s, c.ORDER - s)).hex()


def request(primary, nonce, escape=None, pin=PIN_NORMAL, alternate=False, expiry=1200):
    kind = "spend" if escape is not None else "refresh"
    fields = {kind: primary}
    data = WALLET + struct.pack("<IB", 5, 1 if escape is not None else 2) + framed(primary.encode())
    if escape is not None:
        data += framed(escape.encode()) + framed(pin)
        fields.update(escape=escape, pin=pin.decode())
    fields.update(nonce=nonce, expiry=expiry, policy_version=2, coord_sig="")
    shape = compact({kind: dict(fields, nonce="", **({"pin": ""} if escape is not None else {}))})
    data += framed(nonce.encode()) + struct.pack("<QI", expiry, 2)
    digest = c.tagged("btc-policy/coord-request/v0", data)
    fields["coord_sig"] = alternate_signature(digest) if alternate else low_s_sign((8).to_bytes(32, "big"), digest)
    raw = compact({kind: fields})
    padded = raw.ljust(len(shape) + (912 if escape is not None else 528), b" ")
    return raw, padded, fields["coord_sig"].encode(), digest


def envelope(payload, nonce, stamp=1000, revision=5, kind=b"request", wallet=WALLET, manifest=MANIFEST, key=13,
             sender=2, recipient=1):
    data = base64.b64encode(payload)
    nonce = bytes([nonce]) * 16 if isinstance(nonce, int) else nonce
    outer = dict(msg_type=kind.decode(), protocol_version=revision, wallet_id=wallet.hex(),
                 manifest_hash=manifest.hex(), sender_node_id=sender, recipient_node_id=recipient,
                 payload_b64=data.decode(), nonce=nonce.hex(), timestamp=stamp)
    preimage = (framed(kind) + struct.pack("<I", revision) + wallet + manifest +
                struct.pack("<HH", sender, recipient) + framed(data) + framed(nonce) + struct.pack("<Q", stamp))
    outer["channel_sig"] = low_s_sign(key.to_bytes(32, "big"), c.tagged("btc-policy/channel-envelope/v0", preimage))
    return compact(outer).ljust(511 + len(data), b" ")


def partial(outputs, signer=2, scalar=14, purpose="spend"):
    tx, point, sequence, digest = member_bytes(outputs)
    fee = 10000 - sum(amount for _, amount in outputs)
    outs = b"".join(struct.pack(">IBQ", 1, script, amount) for script, amount in outputs)
    commit = (WALLET + struct.pack(">III", 2, 0, 1) + point[:32] +
              struct.pack(">II", 0, int.from_bytes(sequence, "little")) +
              struct.pack(">I", len(outputs)) + outs + struct.pack(">QQI", fee, 1200, 2))
    user = bytes.fromhex(low_s_sign((1).to_bytes(32, "big"), digest))
    user_hash = c.tagged("btc-policy/user-sig-hash/v0", struct.pack("<I", len(user)) + user + b"\1")
    return dict(commitment_id=c.sha256(commit).hex(), wallet_id=WALLET.hex(),
                txid=c.sha256(c.sha256(tx))[::-1].hex(), input=0, signer_node_id=signer,
                sighash_type=1, spend_purpose=purpose, user_sig_hash=user_hash.hex(),
                partial_sig=low_s_sign(scalar.to_bytes(32, "big"), digest))


def partial_fixtures(root):
    outputs = [(0x52, 8000), (0x51, 1500)]
    hot = partial(outputs)
    escape = partial([(0x53, 9500)], purpose="escape")
    wrong_txid = "11" * 32
    # A second valid signature with a distinct deterministic nonce.
    _, _, _, digest = member_bytes(outputs)
    nonce = 29
    r = int.from_bytes(c.public(nonce.to_bytes(32, "big"))[1:], "big") % c.ORDER
    s = (int.from_bytes(digest, "big") + r * 14) * pow(nonce, -1, c.ORDER) % c.ORDER
    other = c.utils.encode_dss_signature(r, min(s, c.ORDER - s)).hex()
    messages = {
        "good": hot,
        "duplicate": dict(hot, partial_sig=other),
        "pad": hot,
        "wallet": dict(hot, wallet_id="10" * 32, signer_node_id=0, sighash_type=2, txid=wrong_txid),
        "signer": dict(hot, signer_node_id=0, sighash_type=2, txid=wrong_txid),
        "sighash": dict(hot, sighash_type=2, txid=wrong_txid),
        "expired": dict(hot, txid=wrong_txid),
        "delayed": dict(escape, txid=wrong_txid),
        "hash": dict(hot, user_sig_hash="11" * 32, input=2),
        "input": dict(hot, input=2, partial_sig="00"),
        "signature": dict(hot, partial_sig="00"),
    }
    for nonce, (name, message) in enumerate(messages.items(), 50):
        payload = compact(message).ljust(562, b" ")
        if name == "pad":
            payload = payload[:-1] + b"\t"
        wire = envelope(payload, nonce, kind=b"partial")
        (root / f"partial-{name}.channel").write_bytes(wire)
    (root / "refresh-bump.json").write_bytes(request(psbt([(0x51, 9400)]), "refresh-bump")[0])
    inner = compact(hot).ljust(562, b" ")
    outer = (root / "partial-good.channel").read_bytes()
    return partial_wire_markers(hot["partial_sig"], inner, outer)


def partial_wire_markers(signature, inner, outer):
    # Cross the JSON field boundaries so clean header-only buffers cannot
    # match a plaintext payload marker.
    inner_at = inner.index(b'"partial_sig":"')
    outer_at = outer.index(b'"payload_b64":"')
    b64 = base64.b64encode(inner)
    b64_at = 4 * (inner_at // 3)
    return {"signature hex": signature.encode(), "inner payload": inner[inner_at:inner_at + 96],
            "Base64 body": b64[b64_at:b64_at + 96], "outer envelope": outer[outer_at:outer_at + 160]}


def fixtures(root):
    # Each enrolled slot is its verifier and its role mask. The Duress slot is the first one.
    stretch = lambda pin, byte: c.hash_secret_raw(pin, bytes([byte]) * 16, 1, 32, 1, 32, c.Type.ID)
    for name, pin, byte, role in [("first", PIN_DURESS, 2, 1), ("second", PIN_NORMAL, 1, 0)]:
        verifier, mask = (c.tagged(tag, bytes([byte]) * 16 + stretch(pin, byte))
                          for tag in (c.PIN_VERIFIER_TAG, c.PIN_ROLE_TAG))
        (root / f"{name}.slot").write_bytes(verifier + bytes([mask[0] ^ role]))
    hot = psbt([(0x52, 8000), (0x51, 1500)])
    escape = psbt([(0x53, 9500)])
    wrong = psbt([(0x54, 8000), (0x51, 1500)])
    normal, normal_pad, normal_sig, normal_digest = request(hot, "normal", escape)
    duress, duress_pad, duress_sig, duress_digest = request(hot, "duress", escape, PIN_DURESS)
    second, second_pad, *_ = request(psbt([(0x52, 7000), (0x51, 2500)]), "second", psbt([(0x53, 9400)]), PIN_DURESS)
    locking, locking_pad, *_ = request(hot, "locking", escape, PIN_DURESS)
    # Above the Hot cap of 8500, the one policy refusal that is staged and reaches the peers.
    over = {name: request(psbt([(0x52, 9000), (0x51, 500)]), f"over-{name}", escape, pin)
            for name, pin in (("normal", PIN_NORMAL), ("duress", PIN_DURESS))}
    _, alternate_pad, alternate_sig, _ = request(hot, "duress", escape, PIN_DURESS, alternate=True)
    assert alternate_sig != duress_sig
    # Unauthenticated envelope fields and the channel digest's inputs.
    wallet, manifest, nonce, other = (os.urandom(32), os.urandom(32), os.urandom(16), os.urandom(16))
    # An unknown kind as long as "request" fits the fixed outer overhead and reaches the digest.
    kind = bytes(97 + byte % 26 for byte in os.urandom(7))
    payloads = {
        "unauth-wallet.channel": envelope(duress_pad, nonce, wallet=wallet, manifest=manifest),
        "unauth-digest.channel": envelope(b"", other, kind=kind, key=3),
        "normal.json": normal, "duress.json": duress,
        "history-normal.json": request(hot, "duress", escape)[0],
        "history-later.json": request(wrong, "history-later", escape, expiry=1300)[0],
        "locking.json": locking, "locking.channel": envelope(locking_pad, 9),
        "second.json": second, "second.channel": envelope(second_pad, 10),
        "replay.json": request(hot, "replay", escape)[0],
        "bad-pin.json": request(hot, "bad-pin", escape, PIN_INVALID)[0],
        "refresh.json": request(psbt([(0x51, 9500)]), "refresh")[0],
        "refuse.json": request(wrong, "refuse", escape)[0],
        **{f"over-{name}.json": row[0] for name, row in over.items()},
        **{f"over-{name}.channel": envelope(row[1], n) for n, (name, row) in enumerate(over.items(), 13)},
        "replay.channel": envelope(request(hot, "replay", escape)[1], 15), "duress.channel": envelope(duress_pad, 16),
        "refresh-other.json": request(psbt([(0x51, 9500)], coin=0x12), "refresh-other")[0],
        "refuse-alt.json": request(wrong, "refuse-alt", psbt([(0x53, 9500)], b"different field"))[0],
        "refuse-bad-pin.json": request(wrong, "refuse-pin", escape, PIN_INVALID)[0],
        "refuse-bad-pin-2.json": request(wrong, "refuse-pin-2", escape, PIN_INVALID)[0],
        "refuse-malformed.json": request(wrong, "refuse-bad", "cHNidP8=")[0],
        "no-value.json": request(psbt([(0x52, 8000), (0x51, 1500)], valued=False), "no-value", escape)[0],
        "fan-out.json": request(psbt([(0x52, 7000), (0x51, 1400), (0x51, 1400)]), "fan-out", escape)[0],
        "unpaired.json": request(hot, "unpaired", psbt([(0x53, 9500)], coin=0x12))[0],
        "overspend.json": request(psbt([(0x52, 9000), (0x51, 1500)]), "overspend", escape)[0],
        "exact.channel": envelope(normal_pad, 1),
        "exact-retry.channel": envelope(normal_pad, 7),
        "bad-pin.channel": envelope(request(hot, "bad-pin", escape, PIN_INVALID)[1], 12),
        **{f"unrelayed-{name}.channel": envelope(request(wrong, f"unrelayed-{name}", escape, pin)[1], n)
           for n, (name, pin) in enumerate((("normal", PIN_NORMAL), ("duress", PIN_DURESS)), 17)},
        "exact-after-handoff.channel": envelope(normal_pad, 8),
        "alternate-stale.channel": envelope(alternate_pad, 2, 699),
        "alternate.channel": envelope(alternate_pad, 3), "alternate-late.channel": envelope(alternate_pad, 11),
        "padding.channel": envelope(duress_pad[:-1] + b"\t", 4),
        "version.channel": envelope(duress_pad, 5, revision=4),
        "unknown-kind.channel": envelope(duress_pad, 6, kind=PIN_NORMAL),
        "removed-rungs.json": b'{"spend":{"spend":"","escape":"","escape_bumps":[]}}',
        "removed-clawback.json": b'{"clawback":{"clawback":""}}',
        "unknown.json": b'{"refresh":{"refresh":"","x":0}}',
        "duplicate.json": b'{"refresh":{"refresh":"","refresh":""}}',
    }
    payloads.update({f"resend-{i}.json": request(hot, f"resend-{i}", escape)[0] for i in range(6)})
    for name, bad in [*((name, {"field": field}) for name, field in WITNESS_FIELDS.items()),
                      *((name, {"derivation": field}) for name, field in OUTPUT_FIELDS.items()),
                      *((f"long-{name}", {"longer": name}) for name in LENGTHS)]:
        payloads[f"field-refresh-{name}.json"] = request(psbt([(0x51, 9500)], **bad), f"r-{name}")[0]
        payloads[f"field-hot-{name}.json"] = request(psbt([(0x52, 8000), (0x51, 1500)], **bad), f"h-{name}", escape)[0]
        payloads[f"field-escape-{name}.json"] = request(hot, f"e-{name}", psbt([(0x53, 9500)], **bad))[0]
    sealed = (5, b"\x51")
    payloads["field-refresh-sealed.json"] = request(psbt([(0x51, 9500)], field=sealed), "r-sealed")[0]
    payloads["field-spend-sealed.json"] = request(psbt([(0x52, 8000), (0x51, 1500)], field=sealed), "s-sealed",
                                                  psbt([(0x53, 9500)], field=sealed))[0]
    payloads["field-bad-pin.json"] = request(psbt([(0x52, 8000), (0x51, 1500)], field=(8, b"")), "f-pin", escape,
                                             PIN_INVALID)[0]
    for file, data in payloads.items():
        (root / file).write_bytes(data)
    pins = [PIN_NORMAL, PIN_DURESS, PIN_INVALID]
    signatures = [normal_sig, duress_sig, alternate_sig]
    # No Argon2id output is enrolled, so none may stay: every PIN against either slot.
    transient = [stretch(pin, byte) for pin in pins for byte in (1, 2)]
    transient.extend(c.hash_secret_raw(digest, b"\x90" * 16, 1, 32, 1, 32, c.Type.ID)
                     for digest in (normal_digest, duress_digest))
    # The PSBT is not searched for: it is no secret of `STO-11`, and the history keeps it exactly as it came.
    # The body buffer it came in carries the PIN and the signature, which are.
    return {
        "PIN": pins, "boxed PIN": [boxed(pin) for pin in pins],
        "coordinator signature": signatures + [bytes.fromhex(sig.decode()) for sig in signatures],
        "boxed coordinator signature": [boxed(sig) for sig in signatures],
        "transient Argon2id digest": transient + [boxed(digest) for digest in transient],
        "relay payload": [normal_pad[:180], alternate_pad[:180]],
        "Base64 relay payload": [base64.b64encode(payload)[:180] for payload in (normal_pad, alternate_pad)],
        "channel envelope": [payloads["exact.channel"][:180], payloads["alternate.channel"][:180]],
        # The hex text of each probe's fields before authentication, and the raw digest preimage bytes.
        "unauthenticated envelope field": [wallet, wallet.hex().encode(), manifest, manifest.hex().encode(),
                                           nonce, nonce.hex().encode(), other.hex().encode()],
        "channel digest input": [kind, other],
        "boxed channel signature": [boxed(json.loads(payloads[name])["channel_sig"].encode())
                                    for name in ("exact.channel", "unauth-wallet.channel", "unauth-digest.channel")],
    }


# The allocator returns freed pages to the system after a delay, and a returned page reads as
# zeros. Whether a freed copy of a secret was still readable then depended on scheduling. The
# scanned fixture keeps its freed pages, so the scan reads every one of them.
KEEP_FREED = {"MIMALLOC_PURGE_DELAY": "-1"}


def heap(executable, root, markers, command="s25-ingress-heap", label="S25 ingress"):
    with subprocess.Popen([executable, command, root], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, env=KEEP_FREED) as node:
        try:
            with selectors.DefaultSelector() as ready:
                ready.register(node.stdout, selectors.EVENT_READ)
                assert ready.select(timeout=45) and node.stdout.readline() == b"READY\n", "S25 heap fixture did not finish"
            found, count = scan(node.pid, markers)
            if found:
                raise SystemExit(label + " heap retained " + ", ".join(sorted(found)))
            print(f"{label} heap cleared {count} writable mappings")
        finally:
            node.communicate(input=b"\n", timeout=5)
        assert node.returncode == 0, f"S25 ingress fixture exit {node.returncode}"


def live(executable, root, markers):
    def cleared():
        # A relay owns its payload for a while after the reply, so the node says when its relays have ended,
        # and how many it sent. The one Spend it accepts goes to its two peers; the scan is void without that.
        node.stdin.write(b"\n")
        assert select.select([node.stdout], [], [], 30)[0], "S25 live ingress relay did not end"
        sent = node.stdout.readline()
        assert sent == b"IDLE 2\n", f"S25 live ingress queued no relay for both peers: {sent}"
        found, count = scan(node.pid, markers)
        assert not found, "S25 live ingress heap retained " + ", ".join(sorted(found))
        return count

    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
    with subprocess.Popen([executable, "s25-ingress-listen", root, f"127.0.0.1:{port}"], env=KEEP_FREED,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0) as node:
        try:
            deadline = time.monotonic() + 5
            while True:
                try:
                    with socket.create_connection(("127.0.0.1", port), timeout=1):
                        break
                except ConnectionRefusedError:
                    if time.monotonic() >= deadline or node.poll() is not None:
                        raise
                    time.sleep(0.02)
            for path, file, expected in [("/sign", "normal.json", 200), ("/channel", "exact.channel", 200),
                                         ("/sign", "removed-rungs.json", 400), ("/channel", "version.channel", 400),
                                         ("/channel", "unauth-wallet.channel", 400),
                                         ("/channel", "unauth-digest.channel", 400)]:
                connection = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
                try:
                    connection.request("POST", path, (root / file).read_bytes())
                    reply = connection.getresponse()
                    assert reply.status == expected, f"S25 {path} {file} returned {reply.status}"
                    answer = reply.read()
                    reason = {"normal.json": b'{"accepted":{"commitment_id":', "unauth-wallet.channel": b"WRONG_WALLET",
                              "unauth-digest.channel": b"BAD_CHANNEL_SIG"}
                    assert reason.get(file, b"") in answer, f"S25 live answer to {file}: {answer}"
                finally:
                    connection.close()
            with socket.create_connection(("127.0.0.1", port), timeout=2) as peer:
                peer.sendall(b"POST /channel HTTP/1.1\r\nContent-Length: 5\r\nContent-Length: 6\r\n\r\n")
                assert peer.recv(256).startswith(b"HTTP/1.1 400 "), "S25 channel header refusal precedence"
            cleared()
            # The same request in short pieces, whole and then without its last byte.
            body = (root / "normal.json").read_bytes()
            for sent, expected in ((len(body), b"200"), (len(body) - 1, b"400")):
                with socket.create_connection(("127.0.0.1", port), timeout=10) as peer:
                    peer.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                    message = b"POST /sign HTTP/1.1\r\nContent-Length: %d\r\n\r\n" % len(body) + body[:sent]
                    for start in range(0, len(message), 300):
                        peer.sendall(message[start:start + 300])
                        time.sleep(0.005)
                    peer.shutdown(socket.SHUT_WR)
                    assert peer.recv(256).startswith(b"HTTP/1.1 " + expected), f"S25 /sign in pieces, {sent} bytes"
            print(f"S25 loopback routes cleared {cleared()} writable mappings")
        finally:
            node.terminate()
            node.wait(timeout=5)


def partial_markers(markers):
    return {label: [marker] for label, marker in markers.items()} | {
        "boxed " + label: [boxed(marker)] for label, marker in markers.items()}


def read_partial(peer):
    content = bytearray()
    while b"\r\n\r\n" not in content:
        chunk = peer.recv(2048)
        assert chunk, "S25 partial closed before HTTP headers"
        content += chunk
    header, body = content.split(b"\r\n\r\n", 1)
    assert b"Content-Length: 1263" in header, "S25 partial envelope has wrong wire length"
    while len(body) < 1263:
        chunk = peer.recv(1263 - len(body))
        assert chunk, "S25 partial closed before its complete envelope"
        body += chunk
    assert len(body) == 1263, "S25 partial did not use exact outer padding"
    outer = json.loads(body)
    assert outer["msg_type"] == "partial" and outer["protocol_version"] == 5
    assert outer["sender_node_id"] == 1 and outer["recipient_node_id"] == 2
    b64 = outer["payload_b64"].encode()
    header = (framed(b"partial") + struct.pack("<I", 5) + WALLET + MANIFEST +
              struct.pack("<HH", 1, 2) + framed(b64) + framed(bytes.fromhex(outer["nonce"])) +
              struct.pack("<Q", outer["timestamp"]))
    digest = c.tagged("btc-policy/channel-envelope/v0", header)
    assert outer["channel_sig"] == low_s_sign((12).to_bytes(32, "big"), digest)
    inner = base64.b64decode(b64, validate=True)
    expected = partial([(0x52, 8000), (0x51, 1500)], signer=1, scalar=12)
    assert inner == compact(expected).ljust(562, b" "), "S25 emitted a different partial than its journal row"
    return partial_wire_markers(expected["partial_sig"], inner, body), inner, outer["nonce"]


def partial_dispatch(executable, root, mode, heap_labels=()):
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(4)
        listener.settimeout(12)
        endpoint = f"127.0.0.1:{listener.getsockname()[1]}"
        with subprocess.Popen([executable, "s25-partial-dispatch", root, endpoint, mode], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, env=KEEP_FREED) as node:
            def receive(response):
                conn, _ = listener.accept()
                with conn:
                    conn.settimeout(5)
                    if response is None:
                        if conn.recv(1):
                            raise SystemExit("S25 poison race wrote socket bytes" if mode in ("poison", "race")
                                             else "S25 expired retry wrote socket bytes")
                        return None
                    result = read_partial(conn)
                    status, answer = response
                    conn.sendall(f"HTTP/1.1 {status}\r\nContent-Length: {len(answer)}\r\n\r\n".encode() + answer)
                    return result

            try:
                if mode == "poison":
                    receive(None)
                elif mode == "race":
                    receive(("409 Conflict", b'{"status":"UNKNOWN_CANDIDATE"}'))
                    receive(None)
                else:
                    markers, first, nonce = receive(("409 Conflict", b'{"status":"UNKNOWN_CANDIDATE"}'))
                    if mode == "expiry":
                        receive(None)
                    else:
                        _, retried, fresh_nonce = receive(("200 OK", b'{"status":"ACCEPTED"}'))
                        assert first == retried and nonce != fresh_nonce, "S25 retry changed the queued partial"
                with selectors.DefaultSelector() as ready:
                    ready.register(node.stdout, selectors.EVENT_READ)
                    assert ready.select(timeout=12) and node.stdout.readline() == b"READY\n", "S25 dispatch fixture failed"
                if heap_labels:
                    scan_for = partial_markers(markers)
                    found, count = scan(node.pid, {label: scan_for[label] for label in heap_labels})
                    if found:
                        raise SystemExit("S25 partial dispatch heap retained " + ", ".join(sorted(found)))
                    print(f"S25 partial dispatch heap cleared {count} writable mappings")
            finally:
                node.stdin.close()
                try:
                    node.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
            assert node.returncode == 0, f"S25 dispatch fixture exited {node.returncode}"


ACCEPTED = ("200 OK", b'{"status":"ACCEPTED"}')
LIMITED = "429 Too Many Requests"


def answer_partial(conn, response):
    status, answer = response
    conn.sendall(f"HTTP/1.1 {status}\r\nContent-Length: {len(answer)}\r\n\r\n".encode() + answer)


def partial_schedule(executable, root, mode):
    """The release pass's partial delivery follows the channel retry schedule. With failover, the
    partial reaches the third pinned endpoint after the first refuses and the second stays silent
    past the one second left, each with a fresh envelope. With limited, it keeps the waits its peer
    asks for, backs off after an unknown candidate, and caps a wait at the time left."""
    with socket.socket() as refused, socket.create_server(("127.0.0.1", 0)) as silent, \
            socket.create_server(("127.0.0.1", 0)) as live:
        refused.bind(("127.0.0.1", 0))  # bound and never listening, so connections are refused
        pinned = (refused, silent, live) if mode == "failover" else (live,)
        endpoints = ",".join(f"127.0.0.1:{s.getsockname()[1]}" for s in pinned)
        silent.settimeout(12)
        live.settimeout(12)
        with subprocess.Popen([executable, "s25-partial-schedule", root, endpoints, mode], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, env={}) as node:
            try:
                if mode == "failover":
                    try:
                        held, _ = silent.accept()
                        with held:
                            held.settimeout(5)
                            _, first, nonce = read_partial(held)
                            begun = time.monotonic()
                            conn, _ = live.accept()
                            waited = time.monotonic() - begun
                    except TimeoutError:
                        raise SystemExit("S25 partial did not fail over to its next pinned endpoint") from None
                    with conn:
                        conn.settimeout(5)
                        _, second, fresh = read_partial(conn)
                        answer_partial(conn, ACCEPTED)
                    if waited > 4:
                        raise SystemExit("S25 partial send outlasted the time left before its deadline")
                    assert first == second and nonce != fresh, "S25 partial failover reused its envelope"
                else:
                    responses = [(LIMITED, b'{"status":"RATE_LIMITED","retry_after_secs":3}'),
                                 ("409 Conflict", b'{"status":"UNKNOWN_CANDIDATE"}'),
                                 (LIMITED, b'{"status":"RATE_LIMITED","retry_after_secs":30}'), ACCEPTED]
                    answered = None
                    for step, response in enumerate(responses):
                        try:
                            conn, _ = live.accept()
                        except TimeoutError:
                            raise SystemExit("S25 partial waited past the time left before its deadline"
                                             if response is ACCEPTED else "S25 partial was not sent again") from None
                        gap = time.monotonic() - answered if answered is not None else 0
                        if step == 1 and gap < 2.9:
                            raise SystemExit("S25 partial retried before the interval its peer asked for")
                        if step == 2 and gap < 0.9:
                            raise SystemExit("S25 partial retried an unknown candidate without backing off")
                        if step == 3 and gap > 6:
                            raise SystemExit("S25 partial waited past the time left before its deadline")
                        with conn:
                            conn.settimeout(5)
                            read_partial(conn)
                            answer_partial(conn, response)
                            answered = time.monotonic()
                with selectors.DefaultSelector() as ready:
                    ready.register(node.stdout, selectors.EVENT_READ)
                    assert ready.select(timeout=12) and node.stdout.readline() == b"READY\n", \
                        "S25 partial schedule fixture failed"
            finally:
                node.stdin.close()
                try:
                    node.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
            assert node.returncode == 0, f"S25 partial schedule fixture exited {node.returncode}"
    print(f"S25 partial schedule {mode} passed")


def link_sever(executable, root, size, hold):
    """The listener's window stays shut until poison returns. Any byte past what reached it by then left later."""
    with socket.socket() as listener:
        listener.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        listener.settimeout(12)
        endpoint = f"127.0.0.1:{listener.getsockname()[1]}"
        with subprocess.Popen([executable, "s25-link-sever", root, endpoint, str(size),
                               "hold" if hold else "finish"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, env={}) as node:
            try:
                conn, _ = listener.accept()
                with conn, selectors.DefaultSelector() as ready:
                    ready.register(node.stdout, selectors.EVENT_READ)
                    if not (ready.select(timeout=12) and node.stdout.readline() == b"READY\n"):
                        raise SystemExit("S25 link sever fixture failed")
                    arrived = struct.unpack("i", fcntl.ioctl(conn, termios.FIONREAD, bytes(4)))[0]
                    conn.settimeout(5)
                    count = 0
                    try:
                        while chunk := conn.recv(1 << 16):
                            count += len(chunk)
                    except (ConnectionResetError, TimeoutError):
                        pass
                    print(f"S25 {size}-byte write: {arrived} bytes before poison returned, {count} in all")
                    assert arrived < size, "S25 sever fixture delivered every byte before poison"
                    if count != arrived:
                        raise SystemExit("S25 severed write sent bytes after poison")
            finally:
                node.stdin.close()
                try:
                    node.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
            assert node.returncode == 0, f"S25 link sever fixture exited {node.returncode}"


def varint(data, pos):
    first = data[pos]
    if first < 0xfd:
        return first, pos + 1
    size = {0xfd: 2, 0xfe: 4, 0xff: 8}[first]
    return int.from_bytes(data[pos + 1:pos + 1 + size], "little"), pos + 1 + size


def finalized_txid(raw):
    """Check the normal-branch witness shape and return the non-witness txid."""
    assert raw[4:6] == b"\0\1", "S25 handoff bytes lack the witness marker"
    count, pos = varint(raw, 6)
    for _ in range(count):
        size, pos = varint(raw, pos + 36)
        pos += size + 4
    outputs, pos = varint(raw, pos)
    for _ in range(outputs):
        size, pos = varint(raw, pos + 8)
        pos += size
    end = pos
    items, pos = varint(raw, pos)
    stack = []
    for _ in range(items):
        size, pos = varint(raw, pos)
        stack.append(raw[pos:pos + size])
        pos += size
    assert count == 1 and pos == len(raw) - 4, "S25 handoff witness framing"
    assert len(stack) == 6 and stack[0] == b"" and stack[-2:] == [b"\1", b"\x51"], "S25 handoff witness stack"
    return c.sha256(c.sha256(raw[:4] + raw[6:end] + raw[-4:]))[::-1].hex()


def relay_dispatch(executable, root, mode):
    """The installed relay transport posts one padded revision-5 envelope, or nothing once poisoned.
    A busy peer gets the same envelope again, and the re-send copy is wiped after delivery."""
    hot, escape = psbt([(0x52, 8000), (0x51, 1500)]), psbt([(0x53, 9500)])
    expected = request(hot, "normal", escape)[1]
    answers = [b'{"status":"ACCEPTED"}']
    if mode == "busy":
        answers.insert(0, b'{"status":"RATE_LIMITED","retry_after_secs":3}')
    if mode == "expire":
        answers = [b'{"status":"RATE_LIMITED","retry_after_secs":1}']
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(4)
        listener.settimeout(12)
        endpoint = f"127.0.0.1:{listener.getsockname()[1]}"
        with subprocess.Popen([executable, "s25-relay-dispatch", root, endpoint, mode], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, env=KEEP_FREED) as node:
            try:
                asked = None
                for answer in answers:
                    try:
                        conn, _ = listener.accept()
                    except TimeoutError:
                        raise SystemExit("S25 relay did not retry an unavailable initial connection"
                                         if mode == "recover" else
                                         "S25 relay did not send again to a busy peer") from None
                    if mode == "busy" and asked is not None and time.monotonic() < asked + 2.9:
                        raise SystemExit("S25 relay retried before the interval its peer asked for")
                    with conn:
                        conn.settimeout(5)
                        if mode == "poison":
                            if conn.recv(1):
                                raise SystemExit("S25 poisoned relay wrote socket bytes")
                            break
                        outer = read_request(conn)
                        assert (outer["msg_type"], outer["protocol_version"], outer["recipient_node_id"]) == \
                            ("request", 5, 2), "S25 relay envelope header"
                        assert base64.b64decode(outer["payload_b64"], validate=True) == expected, \
                            "S25 relay sent a different padded request"
                        status = "429 Too Many Requests" if b"RATE" in answer else "200 OK"
                        asked = time.monotonic()
                        conn.sendall(f"HTTP/1.1 {status}\r\nContent-Length: {len(answer)}\r\n\r\n".encode() + answer)
                with selectors.DefaultSelector() as ready:
                    ready.register(node.stdout, selectors.EVENT_READ)
                    assert ready.select(timeout=12) and node.stdout.readline() == b"READY\n", "S25 relay fixture failed"
                if mode in {"busy", "expire", "recover"}:
                    deadline = time.monotonic() + 5
                    while (found := scan(node.pid, {"re-send copy": [PIN_NORMAL]})[0]) and time.monotonic() < deadline:
                        time.sleep(0.2)
                    if found:
                        raise SystemExit("S25 relay kept its re-send copy after delivery")
            finally:
                node.stdin.close()
                try:
                    node.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    assert node.returncode == 0, f"S25 relay fixture exit {node.returncode}"
    print(f"S25 installed relay transport {mode} passed")


def relay_silent(executable, root):
    """One peer accepts and never answers. The other still gets its Carrier at once, and /sign answers in time."""
    with socket.create_server(("127.0.0.1", 0)) as silent, socket.create_server(("127.0.0.1", 0)) as ready:
        endpoints = ",".join(f"127.0.0.1:{listener.getsockname()[1]}" for listener in (silent, ready))
        with subprocess.Popen([executable, "s25-relay-dispatch", root, endpoints, "silent"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, env={}) as node:
            try:
                silent.settimeout(12)
                held, _ = silent.accept()
                # Each peer has its own sending worker, so the other peer's Carrier leaves at once.
                # The silent peer stays held until the node answers, so a late /sign reply shows as well.
                begun = time.monotonic()
                ready.settimeout(8)
                try:
                    conn, _ = ready.accept()
                except TimeoutError:
                    conn = None
                late = time.monotonic() - begun > 2
                with held:
                    if conn:
                        with conn:
                            conn.settimeout(5)
                            assert read_request(conn)["recipient_node_id"] == 2, "S25 relay envelope recipient"
                            answer = b'{"status":"ACCEPTED"}'
                            conn.sendall(f"HTTP/1.1 200 OK\r\nContent-Length: {len(answer)}\r\n\r\n".encode() + answer)
                    ready_line = node.stdout.readline()
                if late:
                    raise SystemExit("S25 silent peer delayed another peer's Carrier")
                assert ready_line == b"READY\n", "S25 silent relay fixture failed"
            finally:
                node.stdin.close()
                silent.close()
                try:
                    node.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    assert node.returncode == 0, f"S25 silent relay fixture exit {node.returncode}"
    print("S25 silent peer kept neither the reply nor another peer waiting")


def read_request(conn):
    content = bytearray()
    while b"\r\n\r\n" not in content:
        chunk = conn.recv(4096)
        assert chunk, "S25 handoff closed before HTTP headers"
        content += chunk
    header, body = bytes(content).split(b"\r\n\r\n", 1)
    length = next(int(line.split(b":")[1]) for line in header.split(b"\r\n")
                  if line.lower().startswith(b"content-length:"))
    while len(body) < length:
        chunk = conn.recv(length - len(body))
        assert chunk, "S25 handoff closed before its body"
        body += chunk
    return json.loads(body)


def handoff_live(executable, root, mode):
    """A loopback Bitcoin Core. In `race`, poison lands inside the fence and no byte may arrive."""
    expected = partial([(0x52, 8000), (0x51, 1500)])["txid"]
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(4)
        listener.settimeout(12)
        endpoint = f"127.0.0.1:{listener.getsockname()[1]}"
        with subprocess.Popen([executable, "s25-handoff", root, endpoint, mode], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, env={}) as node:
            try:
                def reply(conn, **row):
                    answer = json.dumps([dict(jsonrpc="2.0", id=0, **row)]).encode()
                    conn.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % len(answer) + answer)

                def tip_at(tip):
                    return dict(blocks=1, bestblockhash=f"{tip:064x}")

                exact = None
                for attempt in range(2):
                    for index, method in enumerate(("getblockchaininfo", "testmempoolaccept", "getblockchaininfo")):
                        conn, _ = listener.accept()
                        with conn:
                            conn.settimeout(5)
                            [call] = read_request(conn)
                            assert call["method"] == method, f"S25 expected {method} before handoff"
                            if method == "getblockchaininfo":
                                tip = 18 if mode == "stale" and attempt == 1 and index == 2 else 17
                                reply(conn, result=tip_at(tip))
                            else:
                                tx = call["params"][0][0]
                                assert finalized_txid(bytes.fromhex(tx)) == expected
                                assert exact is None or tx == exact, "S25 preflight changed the finalized bytes"
                                exact = tx
                                row = dict(txid=expected, allowed=True)
                                if mode == "resident" and attempt == 1:
                                    row.update(allowed=False, **{"reject-reason": "txn-already-in-mempool"})
                                reply(conn, result=[row])
                if mode not in ("stale", "resident"):
                    conn, _ = listener.accept()
                    with conn:
                        conn.settimeout(5)
                        if mode == "race":
                            try:
                                first = conn.recv(1)
                            except ConnectionResetError:
                                first = b""
                            if first:
                                raise SystemExit("S25 poison race handed transaction bytes to the backend")
                        else:
                            [call] = read_request(conn)
                            assert call["method"] == "sendrawtransaction", "S25 handoff used the wrong method"
                            assert call["params"][0] == exact, "S25 handed off a different transaction than its proposal"
                            if mode == "broadcast":
                                reply(conn, result=expected)
                            else:
                                reply(conn, error={"code": -26, "message": "min relay fee not met"})
                with selectors.DefaultSelector() as ready:
                    ready.register(node.stdout, selectors.EVENT_READ)
                    assert ready.select(timeout=12) and node.stdout.readline() == b"READY\n", \
                        f"S25 {mode} handoff fixture failed"
                print(f"S25 loopback {mode} handoff passed")
            finally:
                node.stdin.close()
                try:
                    node.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
            assert node.returncode == 0, f"S25 handoff fixture exited {node.returncode}"


def operator_live(executable, root, mode):
    """A loopback listener on the configured port. One that cannot prove the credential over this
    session's challenge is never sent the parent, and a bare 200 is not an export."""
    credential = os.urandom(32)

    def tamper(path, request, status, reply):
        if path == "/session" and mode == "impostor":
            return 200, {**reply, "proof": "0" * 128}
        if path == "/session" and mode == "replay":
            earlier = {**request, "challenge": "11" * 32}
            return 200, {**reply, "proof": mac(credential, "listener", earlier, reply["answer"])}
        if path == "/export" and mode == "unreceipted":
            return 200, {"accepted": True}
        if path == "/export" and mode == "declined":
            return 403, {}
        return status, reply

    with Operator(credential, tamper) as listener:
        thread = threading.Thread(target=listener.serve_forever)
        thread.start()
        try:
            endpoint = f"127.0.0.1:{listener.server_port}"
            fixture = subprocess.run([executable, "s25-operator", root, endpoint, credential.hex(), mode], env={},
                                     timeout=30)
        finally:
            listener.shutdown()
            thread.join()
    if listener.errors:
        raise SystemExit(f"S25 escape operator listener failed: {listener.errors[0]}")
    refused = mode in ("impostor", "replay")
    if refused and listener.parents:
        raise SystemExit(f"S25 unproven escape operator was sent the parent: {mode}")
    if fixture.returncode:
        raise SystemExit(fixture.returncode)
    assert len(listener.sessions) == (1 if refused else 2) and not listener.rejected, "S25 escape operator sessions"
    if not refused:
        (_, parent), = listener.parents
        expected = partial([(0x53, 9500)])["txid"]
        assert (parent["txid"], parent["recipient"], parent["wallet_id"]) == (expected, 70, WALLET.hex())
        assert finalized_txid(bytes.fromhex(parent["hex"])) == expected, "S25 escape operator parent bytes"
    print(f"S25 {mode} escape operator passed")


def partial_checks(executable, root, mode):
    labels = partial_fixtures(root)
    if mode == "--partial-unit":
        subprocess.run([executable, "s25-partials", root], check=True)
    elif mode in ("--partial-poison", "--partial-race", "--partial-expiry"):
        partial_dispatch(executable, root, mode.removeprefix("--partial-"))
    elif mode in ("--partial-failover", "--partial-limited"):
        partial_schedule(executable, root, mode.removeprefix("--partial-"))
    elif mode == "--partial-schedule":
        partial_schedule(executable, root, "failover")
        partial_schedule(executable, root, "limited")
    elif mode in ("--relay-open", "--relay-poison", "--relay-busy", "--relay-expire", "--relay-recover"):
        relay_dispatch(executable, root, mode.removeprefix("--relay-"))
    elif mode == "--relay-silent":
        relay_silent(executable, root)
    elif mode == "--handoff-unit":
        subprocess.run([executable, "s25-assembly", root], check=True)
    elif mode.startswith("--handoff-unit="):
        subprocess.run([executable, "s25-assembly", root, mode.removeprefix("--handoff-unit=")], check=True)
    elif mode.startswith("--handoff-operator-"):
        operator_live(executable, root, mode.removeprefix("--handoff-operator-"))
    elif mode.startswith("--handoff-"):
        handoff_live(executable, root, mode.removeprefix("--handoff-"))
    elif mode == "--partial-link-sever":
        link_sever(executable, root, 16 << 20, True)
        link_sever(executable, root, 128 << 10, False)
    elif mode == "--partial-dispatch-heap":
        partial_dispatch(executable, root, "retry", ("outer envelope",))
    elif mode in ("--partial-hex-heap", "--partial-boxed-heap", "--partial-boxed-payload", "--partial-inner-heap"):
        label = {"--partial-hex-heap": "signature hex", "--partial-boxed-heap": "boxed signature hex",
                 "--partial-boxed-payload": "boxed Base64 body", "--partial-inner-heap": "inner payload"}[mode]
        heap(executable, root, {label: partial_markers(labels)[label]}, "s25-partials-heap", "S25 partial receive")
    else:
        heap(executable, root, partial_markers(labels), "s25-partials-heap", "S25 partial receive")
        partial_dispatch(executable, root, "retry", tuple(partial_markers(labels)))
        partial_dispatch(executable, root, "poison")
        partial_dispatch(executable, root, "race")
        link_sever(executable, root, 16 << 20, True)
        link_sever(executable, root, 128 << 10, False)
        partial_dispatch(executable, root, "expiry")
        partial_schedule(executable, root, "failover")
        partial_schedule(executable, root, "limited")
        print("S25 partial dispatch loopback and receive fixtures passed")
        subprocess.run([executable, "s25-assembly", root], check=True)
        for handoff in ("broadcast", "refused", "race", "stale", "resident"):
            handoff_live(executable, root, handoff)
        for operator in ("honest", "impostor", "replay", "unreceipted", "declined"):
            operator_live(executable, root, operator)
        for relay in ("open", "poison", "busy", "expire", "recover"):
            relay_dispatch(executable, root, relay)
        relay_silent(executable, root)


if __name__ == "__main__":
    # The node reads its configuration, and these fixtures, only from an owner-only file (MAN-33).
    os.umask(0o077)
    exe = ROOT / ".lake/build/bin/node-test"
    with TemporaryDirectory(prefix="s25-ingress-", dir=os.environ.get("TMPDIR") or ROOT / ".lake") as folder:
        root = Path(folder)
        markers = fixtures(root)
        if len(sys.argv) == 2 and sys.argv[1].startswith(("--partial", "--handoff", "--relay")):
            partial_checks(exe, root, sys.argv[1])
        elif len(sys.argv) == 2 and sys.argv[1] == "--unit":
            subprocess.run([exe, "s25-ingress", root], check=True)
        elif len(sys.argv) == 2 and sys.argv[1] == "--pin-heap":
            heap(exe, root, {"PIN": markers["PIN"]})
        elif len(sys.argv) == 2 and sys.argv[1] == "--live":
            live(exe, root, markers)
        elif len(sys.argv) == 2 and sys.argv[1] == "--boxed-heap":
            heap(exe, root, {"boxed PIN": markers["boxed PIN"]})
        else:
            heap(exe, root, markers)
            live(exe, root, markers)
            partial_checks(exe, root, "full")
