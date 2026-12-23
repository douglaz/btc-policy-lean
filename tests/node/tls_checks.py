"""F74 checks over the test binary: the certificate vectors of tests/vectors/f74_tls.json, then
the lifecycle fault worker behind a TLS 1.3 listener, before and after it poisons itself.

`--write` regenerates the vector file from its fixed test keys.
"""
import argparse
import json
import os
from pathlib import Path
import ssl
import socket
import subprocess
import sys

from cryptography import x509
from cryptography.hazmat.primitives.asymmetric import ed25519

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import escape_operator
import lifecycle as l
import raw_tls
import tls as t
from ceremony import insist

VECTORS = Path(__file__).resolve().parents[1] / "vectors/f74_tls.json"
# WIR-42's published blocks: `tls_binding` holds these vectors' certificates under named classes.
PUBLISHED = Path(__file__).resolve().parents[1] / "vectors/protocol-vectors.json"
DER = t.serialization.Encoding.DER


FIRST, LAST = (0x17, b"700101000000Z"), (0x18, b"99991231235959Z")
# `WIR-42`'s three cases: the date bytes alone differ from member 0's certificate.
PUBLISHED_DATES = (("impossible-not-before", 0, (b"701301000000Z", LAST[1])),
                   ("impossible-not-after", 0, (FIRST[1], b"99990230235959Z")),
                   ("past-and-reversed-dates", 4, (b"990101000000Z", b"19710101000000Z")))
# WIR-39 step 1's other limits, each under a fresh signature.
DATES = tuple((name, kind, (date, LAST)) for name, kind, date in (
    ("date-first-year", 4, (0x18, b"00010101000000Z")), ("date-year-zero", 0, (0x18, b"00000101000000Z")),
    ("date-generalized-in-utc-years", 4, (0x18, b"20250101000000Z")),
    ("date-leap-day", 4, (0x17, b"000229235959Z")), ("date-utc-year-50", 0, (0x17, b"500229000000Z")),
    ("date-utc-year-48", 4, (0x17, b"480229000000Z")),
    ("date-century-not-leap", 0, (0x18, b"19000229000000Z")), ("date-month-zero", 0, (0x17, b"700001000000Z")),
    ("date-day-zero", 0, (0x17, b"700100000000Z")), ("date-day-31", 0, (0x17, b"700431000000Z")),
    ("date-hour-24", 0, (0x17, b"700101240000Z")), ("date-minute-60", 0, (0x17, b"700101006000Z")),
    ("date-second-60", 0, (0x17, b"700101000060Z")), ("date-no-seconds", 0, (0x17, b"7001010000Z")),
    ("date-offset", 0, (0x17, b"700101000000+0000")), ("date-fraction", 0, (0x18, b"19700101000000.5Z")),
    ("date-lowercase-zone", 0, (0x17, b"700101000000z")), ("date-utc-with-century", 0, (0x17, b"19700101000000Z")),
    ("date-generalized-without-century", 0, (0x18, b"700101000000Z"))))


def redated(der, first, last):
    """`der` with its two date texts replaced and its signature left as it was."""
    insist(der.count(FIRST[1] + b"\x18\x0f" + LAST[1]) == 1, "the member certificate's dates are not where expected")
    return der.replace(FIRST[1] + b"\x18\x0f" + LAST[1], first + b"\x18\x0f" + last)


def scalar(label):
    return c.sha256(f"f74 vector {label}".encode())


def build():
    """Fixed test keys, and certificates with the class a node gives each: 0 for one it cannot
    use, 1 for one bound to no sealed key, 2 for the coordinator's, 4 + i for member i's."""
    manifest = c.sha256(b"f74 vector manifest").hex()
    keys = {name: scalar(name) for name in ("coordinator", "stranger", "member 0", "member 1", "member 2")}
    cases = []

    def case(name, kind, signer=None, tag=None, over=manifest, **signing):
        made = t.Identity(manifest=over, tag=tag, scalar=signer and keys[signer], seed=scalar(f"tls {name}"),
                          **signing)
        bound = {"signer": signer, "tag": tag, "signed_manifest_hash": over, "proof": made.proof.hex()} if tag else {}
        cases.append({"name": name, "class": kind, "tls_public_key": made.public.hex()} | bound |
                     {"certificate": made.der.hex()})
        return made

    member = case("member-0", 4, "member 0", t.CHANNEL)
    case("member-2", 6, "member 2", t.CHANNEL)
    case("coordinator", 2, "coordinator", t.COORDINATOR)
    case("unbound", 1)
    case("stranger", 1, "stranger", t.CHANNEL)
    case("member-under-coordinator-tag", 1, "member 1", t.COORDINATOR)
    case("coordinator-under-channel-tag", 1, "coordinator", t.CHANNEL)
    case("other-manifest", 1, "member 0", t.CHANNEL, over=c.sha256(b"f74 vector other manifest").hex())
    case("high-s", 1, "member 0", t.CHANNEL, high=True)
    # A proof made for another TLS key, and one left in DER instead of 64 bytes.
    other = ed25519.Ed25519PrivateKey.from_private_bytes(scalar("tls other-tls-key"))
    r, s = (int.from_bytes(half, "big") for half in (member.proof[:32], member.proof[32:]))
    again = ed25519.Ed25519PrivateKey.from_private_bytes(scalar("tls member-0"))
    insist(t.written(again, member.proof) == member.der, "the harness writes another certificate than its library")
    for name, kind, der in (
            ("other-tls-key", 1, t.certificate(other, member.proof).public_bytes(DER)),
            ("der-proof", 1, t.certificate(again, c.utils.encode_dss_signature(r, s)).public_bytes(DER)),
            ("p256-key", 0, t.certificate(c.ec.derive_private_key(int.from_bytes(scalar("tls p256"), "big"),
                                                                  c.ec.SECP256R1()), None, c.hashes.SHA256(),
                                          ecdsa_deterministic=True).public_bytes(DER)),
            # WIR-39 step 1: 324 bytes that decode, with the proof in place, but are BER and not DER.
            ("critical-false", 0, t.written(again, member.proof, "btc-policy-n", critical=b"\1\1\0")),
            ("long-form-key", 0, t.written(again, member.proof, "btc-policy-nod", long="key")),
            ("long-form-subject", 0, t.written(again, member.proof, "btc-policy-nod", long="subject")),
            ("unused-bits", 0, t.written(again, member.proof, unused=True)),
            *((name, kind, redated(member.der, *dates)) for name, kind, dates in PUBLISHED_DATES),
            *((name, kind, t.written(again, member.proof, "btc-policy-node"[:15 - extra], dates=dates))
              for name, kind, dates in DATES
              for extra in [sum(len(text) for _, text in dates) - 28]),
            ("truncated", 0, member.der[:-1]), ("trailing-byte", 0, member.der + b"\0")):
        cases.append({"name": name, "class": kind, "certificate": der.hex()})
    party = lambda name: {"scalar": keys[name].hex(), "pubkey": c.public(keys[name]).hex()}
    return {"binding_oid": t.BINDING.dotted_string, "channel_tag": t.CHANNEL, "coordinator_tag": t.COORDINATOR,
            "manifest_hash": manifest, "coordinator": party("coordinator"),
            "members": [party(f"member {index}") for index in range(3)],
            "bearer": scalar("bearer").hex(), "cases": cases}


def classed(der, data):
    """The class the profile gives a certificate, by this harness's own reading of it."""
    try:
        usable = t.dated(der) and isinstance(x509.load_der_x509_certificate(der).public_key(), ed25519.Ed25519PublicKey)
    except (ValueError, IndexError):
        usable = False
    if not usable:
        return 0
    manifest = data["manifest_hash"]
    for index, member in enumerate(data["members"]):
        if t.bound(der, manifest, t.CHANNEL, bytes.fromhex(member["pubkey"])):
            return 4 + index
    return 2 if t.bound(der, manifest, t.COORDINATOR, bytes.fromhex(data["coordinator"]["pubkey"])) else 1


def vectors():
    data = json.loads(VECTORS.read_text())
    insist(data == build(), "F74 vector regeneration drift")
    for case in data["cases"]:
        insist(classed(bytes.fromhex(case["certificate"]), data) == case["class"],
               f"F74 vector {case['name']}: the harness reads another class")
    result = subprocess.run([l.BIN / "node-test", "tls-vectors", VECTORS], capture_output=True, text=True, timeout=60)
    insist(result.returncode == 0, f"node-test tls-vectors failed: {result.stderr.strip()}")
    print(result.stdout.strip() + f"; the harness reads the same {len(data['cases'])} classes")
    published(data)
    return data


def published(data):
    """WIR-42: every published certificate is one of these vectors, under the same manifest hash,
    keys, OID and tags, and its published class is the one the node gives it above. The node and
    this harness reproduce each published escape-operator proof."""
    published = json.loads(PUBLISHED.read_text())
    binding = published["tls_binding"]
    insist((binding["oid"], binding["channel_tag"], binding["coordinator_tag"], binding["manifest_hash"],
            binding["members"], binding["coordinator"]) ==
           (data["binding_oid"], data["channel_tag"], data["coordinator_tag"], data["manifest_hash"],
            [member["pubkey"] for member in data["members"]], data["coordinator"]["pubkey"]),
           "the published TLS binding block names other keys, tags or manifest hash")
    named = {0: "refused", 1: "unbound", 2: "coordinator"} | {4 + i: f"member-{i}" for i in range(len(data["members"]))}
    ours = {case["certificate"]: named[case["class"]] for case in data["cases"]}
    insist(all(ours.get(case["certificate"]) == case["class"] for case in binding["cases"]),
           "a published TLS binding certificate is missing here or carries another class")
    operator = published["escape_operator"]
    request = {key: operator[key] for key in ("wallet_id", "recipient", "txid", "challenge")}
    insist(all(escape_operator.mac(bytes.fromhex(operator["credential"]), role, request, operator["answer"]) == proof
               for role, proof in operator["proofs"].items()), "the harness does not reproduce a published proof")
    result = subprocess.run([l.BIN / "node-test", "escape-vectors", PUBLISHED], capture_output=True, text=True,
                            timeout=60)
    insist(result.returncode == 0, f"node-test escape-vectors failed: {result.stderr.strip()}")
    print(f"published vectors: {len(binding['cases'])} TLS binding classes match; " + result.stdout.strip())


def member_key():
    """The TLS key of the vectors' member 0 certificate."""
    return ed25519.Ed25519PrivateKey.from_private_bytes(scalar("tls member-0"))


def leaf_alone(root, address, data):
    """WIR-38: the Certificate message holds the leaf and nothing else. A listener serves a caller that
    sends exactly that, and ends the handshake of one that adds a certificate or a byte."""
    ders = {case["name"]: bytes.fromhex(case["certificate"]) for case in data["cases"]}
    leaf, other = ders["member-0"], ders["coordinator"]
    read = lambda listed: raw_tls.answer(address, listed, member_key(), b"GET /healthz HTTP/1.1\r\n\r\n")
    one = raw_tls.entry(leaf)
    insist(read(raw_tls.sized(3, one)).startswith(b"HTTP/1.1 401 "), "a caller that sent its leaf alone was not answered")
    for name, listed in (("another certificate", raw_tls.sized(3, one + raw_tls.entry(other))),
                         ("the leaf twice", raw_tls.sized(3, one + one)),
                         ("an empty entry", raw_tls.sized(3, one + raw_tls.entry(b""))),
                         ("a byte in the list", raw_tls.sized(3, one + b"\0")),
                         ("a byte after the list", raw_tls.sized(3, one) + b"\0"),
                         ("a byte in the entry", raw_tls.sized(3, raw_tls.entry(leaf + b"\0")))):
        insist(read(listed) == b"", f"a caller that sent its leaf and {name} finished its handshake")


def dialer(root, data):
    """The same rule for a node that dials: the endpoint proves member 0's key and sends its leaf alone."""
    ders = {case["name"]: bytes.fromhex(case["certificate"]) for case in data["cases"]}
    leaf, other = (ssl.DER_cert_to_PEM_cert(ders[name]) for name in ("member-0", "coordinator"))
    key = member_key().private_bytes(t.serialization.Encoding.PEM, t.serialization.PrivateFormat.PKCS8,
                                     t.serialization.NoEncryption()).decode()
    for name, chain, expected in (("its leaf alone", leaf, b"authenticated\n"),
                                  ("its leaf and another certificate", leaf + other, b"refused\n"),
                                  ("its leaf twice", leaf + leaf, b"refused\n")):
        c.write_private(root / "endpoint.pem", chain + key)
        served = t.context(root / "endpoint.pem", server=True)
        served.verify_mode = ssl.CERT_NONE
        with socket.create_server((l.HOST, 0)) as endpoint:
            endpoint.settimeout(10)
            address = f"{l.HOST}:{endpoint.getsockname()[1]}"
            with l.Node([l.BIN / "node-test", "tls-dial", VECTORS, address], root) as child:
                plain, _ = endpoint.accept()
                with plain:
                    try:
                        served.wrap_socket(plain, server_side=True).close()
                    except (ssl.SSLError, ConnectionError):
                        pass
                insist(child.line() == expected, f"a dialed endpoint that sent {name} was not {expected.decode().strip()}")
        (root / "endpoint.pem").unlink()
    print("WIR-38: a listener and a dialer take a leaf alone and end the handshake on a second certificate or a byte more")


def listener(root, data, host=l.HOST, wrap=list):
    """One signer behind TLS: who it serves, and that poison changes nothing a caller without
    a credential sees. `wrap` turns the worker's command into one that runs where `host` is."""
    path, port = root / "tls", l.port()
    # The worker reads its fixture only from an owner-only file, as the node does (MAN-33).
    c.write_private(path, "test fixture\n")
    address = (host, port)
    scalars = [bytes.fromhex(member["scalar"]) for member in data["members"]]
    contexts = t.callers(root, data["manifest_hash"], bytes.fromhex(data["coordinator"]["scalar"]), scalars[1])
    def issued_certificate(der):
        insist(len(der) == 324, f"native certificate DER is {len(der)} bytes, expected 324")
        return classed(der, data) == 4

    connect = lambda who: t.Pinned(*address, contexts[who], issued_certificate)
    bearer = {"Authorization": f"Bearer {data['bearer']}"}
    readers = (("coordinator", {}), (None, bearer))
    sign = (b'{"spend":{"spend":"cHNidP8=","escape":"cHNidP8=","pin":"1' + os.urandom(8).hex().encode() +
            b'","nonce":"00","expiry":1,"policy_version":1,"coord_sig":"00"}}')
    worker = [l.BIN / "node-test", "lifecycle", path, f"{host}:{port}", "sign", VECTORS]
    # The key of the vectors below, beside a certificate the client's library sends as it is given.
    key = member_key().private_bytes(
        t.serialization.Encoding.PEM, t.serialization.PrivateFormat.PKCS8, t.serialization.NoEncryption()).decode()
    ber = {case["name"]: ssl.DER_cert_to_PEM_cert(bytes.fromhex(case["certificate"])) for case in data["cases"]
           if case["name"] in ("critical-false", "long-form-key", "long-form-subject")}
    for name, certificate in ber.items():
        c.write_private(root / f"{name}.pem", certificate + key)
    with l.Node(wrap(worker), root) as child:
        insist(child.line() == b"adopted clear\n" and child.line() == b"ready\n", "TLS fault worker readiness")
        for name in ber:
            insist(t.dropped(t.context(root / f"{name}.pem"), address, b"GET /healthz HTTP/1.1\r\n\r\n"),
                   f"a caller whose certificate is not DER finished its handshake: {name}")
        idle = t.unauthenticated(connect)
        t.admission(address, contexts, data["bearer"])
        leaf_alone(root, address, data)
        l.read_bodies(lambda request: t.raw_exchange(connect("coordinator"), request), large=False)
        for who, headers in readers:
            insist(t.exchange(connect(who), "GET", "/pending", headers=headers) == (200, b'{"pending":[]}'),
                   "authenticated read before the fault")
        insist(t.exchange(connect("member"), "GET", "/pending", headers=bearer)[0] == 200,
               "the read credential was refused beside a member certificate")
        insist(t.exchange(connect("coordinator"), "POST", "/sign", sign)[0] == 500, "fault HTTP status")
        child.fixture_line(b"fault verdict passed\n")
        insist(t.unauthenticated(connect) == idle, "unauthenticated reads changed under poison")
        for who, headers in readers:
            insist(t.exchange(connect(who), "GET", "/pending", headers=headers) ==
                   (500, b'{"error":"pending snapshot failed"}'), "pending poison response over TLS")
            l.check_health(json.loads(t.exchange(connect(who), "GET", "/healthz", headers=headers)[1]), True)
        insist(t.dropped(contexts[None], address, t.POST.format("/sign", f"Authorization: Bearer {data['bearer']}\r\n")
                         .encode()), "the read credential reached /sign under poison")
    print("TLS listener: admission by certificate, no handshake with a certificate in BER, one empty 401 for every other reader, the same under poison")


def forms(root, data):
    """The listener at the other routable forms of MAN-4, an IPv6 literal and a host name,
    beside the IPv4 literal above. A connection is served where its pinned endpoint is, or
    where that endpoint's name resolved to at startup, and nowhere else the socket listens. A
    name that resolves to nothing stops the start. The fixture stands on loopback addresses,
    which the test binary's worker takes and an installed node refuses to pin."""
    folder = root / "forms"
    folder.mkdir()
    t.static_hosts(folder, {"node0.vault.test": "127.0.0.1", "node1.vault.test": "::1"})
    made = t.Identity(folder, "coordinator", data["manifest_hash"], t.COORDINATOR,
                      bytes.fromhex(data["coordinator"]["scalar"])).context()

    def worker(name, pinned, listen=None):
        path, port = folder / name, l.port()
        c.write_private(path, "test fixture\n")
        return port, [l.BIN / "node-test", "lifecycle", path, f"{pinned}:{port}", "sign", VECTORS,
                      *([f"{listen}:{port}"] if listen else [])]

    cases = (("ipv6", "[::1]", None, "::1", ()), ("ipv4-on-both-stacks", "127.0.0.1", "[::]", "127.0.0.1", ("::1",)),
             ("ipv6-on-both-stacks", "[::1]", "[::]", "::1", ("127.0.0.1",)),
             ("ipv4-mapped", "[::ffff:127.0.0.1]", None, "127.0.0.1", ()),
             ("name-ipv4", "node0.vault.test", "0.0.0.0", "127.0.0.1", ("127.0.0.2",)),
             ("name-ipv6", "node1.vault.test", None, "::1", ()))
    for name, pinned, listen, served, others in cases:
        port, command = worker(name, pinned, listen)
        with l.Node(command, root) as child:
            insist(child.line() == b"adopted clear\n" and child.line() == b"ready\n",
                   f"TLS fault worker readiness at {pinned}")
            answer = t.exchange(t.Pinned(served, port, made, lambda der: classed(der, data) == 4), "GET", "/pending")
            insist(answer == (200, b'{"pending":[]}'), f"not served at its pinned endpoint: {pinned} at {served}")
            for other in others:
                insist(t.dropped(made, (other, port), b"GET /pending HTTP/1.1\r\n\r\n"),
                       f"served at an address its endpoint does not pin: {pinned} at {other}")
    _, command = worker("name-unknown", "node9.vault.test")
    lost = subprocess.run(command, cwd=root, env={}, capture_output=True, timeout=60)
    insist((lost.returncode, lost.stderr) == (130, b"fixture endpoint does not resolve\n"),
           f"a pinned host name that resolves to nothing started: {lost.returncode} {lost.stderr[:80]}")
    print(f"TLS listener forms: {len(cases)} served at an IPv6 literal or a host name's address only; "
          "an unresolved name stops the start")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the vector file")
    parser.add_argument("--ram-worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.write:
        VECTORS.write_text(json.dumps(build(), indent=1) + "\n")
        return
    if not args.ram_worker:
        script = Path(__file__).resolve()
        os.execvp("sh", ["sh", script.with_name("live-ram.sh"), sys.executable, "-I", script, "--ram-worker"])
    insist(os.getpid() == 1, "TLS checks require their own PID namespace")
    with c.ram_folder("policy-tls-") as root:
        data = vectors()
        listener(root, data)
        dialer(root, data)
        forms(root, data)
    print("TLS: PASS")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"tls: {error}", file=sys.stderr)
        raise SystemExit(1)
