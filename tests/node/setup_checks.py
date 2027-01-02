"""Setup conformance on local endpoints using the installed programs and scripted peers."""
import argparse
from array import array
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, closing
import copy
import fcntl
import http.client
import http.server
import json
import os
from pathlib import Path
import pty
import re
import resource
import select
import signal
import socket
import subprocess
import sys
import termios
import threading
from time import monotonic, sleep

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import kit as k
import lifecycle as l
import setup_wire as wire
import tls as t
from cryptography import x509


def vectors(root, bin):
    fixture = Path(__file__).resolve().parents[1] / "vectors"
    published = json.loads((fixture / "protocol-vectors.json").read_text())["setup"]
    binding = published["binding"]
    cases = []
    for row in binding["cases"]:
        cert = x509.load_der_x509_certificate(bytes.fromhex(row["certificate"]))
        key = cert.public_key().public_bytes(*t.RAW)
        proof = cert.extensions.get_extension_for_oid(t.BINDING).value.value
        cases.append({"name": row["name"], "presented": (key + proof).hex(), "bound": row["bound"]})
    path = root / "setup-vectors.json"
    path.write_text(json.dumps({"setup": published, "bindings": {
        "guardian": binding["guardian_tls_key"], "coordinator": binding["coordinator"], "cases": cases}}))
    subprocess.run([bin / "node-test", "setup-vectors", fixture, path], check=True, timeout=60)


def terminal_pins(operator, root, key, output, source, pins, interrupt=False):
    master, slave = pty.openpty()
    try:
        with wire.memory_input(c.dump(source).encode()) as (file, fd), subprocess.Popen(
                [operator, "setup", "--key", key, "--input", file, "--out", output], cwd=root,
                env={}, stdin=slave, stdout=subprocess.PIPE, stderr=subprocess.PIPE, pass_fds=(fd,)) as child:
            try:
                pending = b""
                transcript = b""
                exchanges = [(b"Type yes to confirm:\n", b"yes", True),
                             (b"Type yes if they all show this code.\n", b"yes", True)]
                for label, pin in zip((b"Normal", b"Duress"), pins, strict=True):
                    exchanges.extend([(label + b" PIN\n", pin, False), (b"Repeat " + label + b" PIN\n", pin, False)])
                for prompt, answer, echo in exchanges:
                    end = monotonic() + 10
                    while prompt not in pending:
                        ready = select.select([child.stderr], [], [], max(0, end - monotonic()))[0]
                        c.insist(ready, "setup stopped before its terminal prompt")
                        chunk = os.read(child.stderr.fileno(), 4096)
                        c.insist(chunk, "setup ended before its terminal prompt")
                        pending += chunk
                    heard, pending = pending.split(prompt, 1)
                    transcript += heard + prompt
                    if prompt == b"Normal PIN\n":
                        c.insist(resource.prlimit(child.pid, resource.RLIMIT_CORE) == (0, 0),
                                 "the coordinator allowed core dumps during PIN input")
                    c.insist(bool(termios.tcgetattr(slave)[3] & termios.ECHO) is echo,
                             "setup used the wrong terminal echo mode at a confirmation or PIN prompt")
                    if interrupt and prompt == b"Repeat Normal PIN\n":
                        child.send_signal(signal.SIGINT)
                        break
                    os.write(master, answer + b"\n")
                out, err = child.communicate(timeout=30)
                if interrupt:
                    c.insist(bool(termios.tcgetattr(slave)[3] & termios.ECHO),
                             "interrupting setup left PIN echo disabled")
                return subprocess.CompletedProcess(child.args, child.returncode, out, transcript + pending + err)
            finally:
                if child.poll() is None:
                    child.kill()
    finally:
        os.close(master)
        os.close(slave)


def named_listener(root, bin, auth):
    """A second resolution of the first endpoint would fail in this process."""
    shim = root / "resolve-once.so"
    subprocess.run(["cc", "-shared", "-fPIC", "-x", "c", "-", "-ldl", "-o", shim], input=b"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <netdb.h>
#include <stdatomic.h>
#include <string.h>

int getaddrinfo(const char *name, const char *service, const struct addrinfo *hints,
                struct addrinfo **out)
{
    static atomic_int calls;
    int (*resolve)(const char *, const char *, const struct addrinfo *, struct addrinfo **)
        = dlsym(RTLD_NEXT, "getaddrinfo");
    if (name != NULL && strcmp(name, "setup-host.test") == 0) {
        if (atomic_fetch_add(&calls, 1) != 0)
            return EAI_NONAME;
        name = "127.0.0.1";
    }
    return resolve(name, service, hints, out);
}
""", check=True, timeout=15)
    port = l.port()
    wrap = lambda command: ["env", f"LD_PRELOAD={shim}", *command]
    with l.Guardian(bin / "btc-policy-node", root / "named", [f"setup-host.test:{port}"], auth, wrap=wrap):
        with socket.create_connection(("127.0.0.1", port), timeout=2):
            pass


def locked_setup_header(root, bin, auth):
    """Where a byte of a setup header goes, and whether its pages are zero when they are given back: after a
    malformed header, and when the reader stops in the middle of one, at its limit or because the caller left."""
    shim, seen = root / "head-read.so", root / "head-read"
    subprocess.run(["cc", "-shared", "-fPIC", "-x", "c", "-", "-ldl", "-o", shim], input=br"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned char *volatile mark;

int munmap(void *bytes, size_t size)
{
    int (*unmap)(void *, size_t) = dlsym(RTLD_NEXT, "munmap");
    unsigned char *at = bytes, *marked = mark;
    if (marked >= at && marked < at + size) {
        mark = NULL;
        size_t kept = 0;
        for (; marked < at + size; ++marked)
            kept += *marked != 0;
        FILE *seen = fopen(getenv("FIXTURE_HEAD_READ"), "a");
        fputs(kept ? " kept" : " wiped", seen);
        fclose(seen);
    }
    return unmap(bytes, size);
}

int SSL_read(void *ssl, void *bytes, int size)
{
    int (*read)(void *, void *, int) = dlsym(RTLD_NEXT, "SSL_read");
    int got = read(ssl, bytes, size);
    if (got != 1 || *(unsigned char *)bytes != 255)
        return got;
    FILE *maps = fopen("/proc/self/smaps", "r");
    FILE *seen = fopen(getenv("FIXTURE_HEAD_READ"), "w");
    char line[512];
    unsigned long start, end;
    int at = 0;
    while (fgets(line, sizeof(line), maps)) {
        if (sscanf(line, "%lx-%lx", &start, &end) == 2)
            at = start <= (uintptr_t)bytes && (uintptr_t)bytes < end;
        if (at && strncmp(line, "VmFlags:", 8) == 0) {
            fputs(strstr(line, " lo ") ? "locked" : "unlocked", seen);
            break;
        }
    }
    fclose(seen);
    fclose(maps);
    mark = bytes;
    return got;
}
""", check=True, timeout=15)
    port = l.port()
    wrap = lambda command: ["env", f"LD_PRELOAD={shim}", f"FIXTURE_HEAD_READ={seen}", *command]
    with l.Guardian(bin / "btc-policy-node", root / "head-guardian", [f"{l.HOST}:{port}"], auth, wrap=wrap):
        start = b'POST /setup/prepare HTTP/1.1\r\n{"normal_pin":"\xff'
        for name, head in (("malformed", start + b'"}\r\n\r\n'), ("too long", start.ljust(16384, b"9")), ("cut off", start)):
            seen.unlink(missing_ok=True)
            with closing(t.context().wrap_socket(socket.create_connection((l.HOST, port), timeout=5))) as peer:
                peer.sendall(head)
                if head != start:
                    response = http.client.HTTPResponse(peer)
                    response.begin()
                    c.insist(response.status == 400, "setup accepted a malformed header before the body")
                    response.read()
            end, text = monotonic() + 20, ""
            while len(text.split()) < 2 and monotonic() < end:
                sleep(0.05)
                text = seen.read_text() if seen.exists() else ""
            c.insist(text.startswith("locked"), "setup read a malformed header byte into ordinary memory")
            c.insist(text == "locked wiped", f"setup gave back the memory of a header that was {name}: {text}")


def modeless_parent(root):
    """Report a mode-less filesystem only for the read credential directory."""
    shim = root / "modeless.so"
    subprocess.run(["cc", "-shared", "-fPIC", "-x", "c", "-", "-ldl", "-o", shim], input=b"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <linux/magic.h>
#include <stdlib.h>
#include <string.h>
#include <sys/vfs.h>

int statfs(const char *path, struct statfs *info)
{
    int (*original)(const char *, struct statfs *) = dlsym(RTLD_NEXT, "statfs");
    int result = original(path, info);
    const char *marked = getenv("FIXTURE_MODELESS_DIRECTORY");
    if (result == 0 && marked != NULL && strcmp(path, marked) == 0)
        info->f_type = MSDOS_SUPER_MAGIC;
    return result;
}
""", check=True, timeout=15)
    directory = root / "modeless"
    directory.mkdir()
    return directory, {"LD_PRELOAD": str(shim), "FIXTURE_MODELESS_DIRECTORY": str(directory)}


def real_node(root, bin, inventory):
    """A real guardian distinguishes framing, authentication and state-changing refusals."""
    with ExitStack() as stack:
        backend = stack.enter_context(http.server.ThreadingHTTPServer((l.HOST, 0), l.Fake))
        stack.enter_context(l.backend_running(backend))
        command = [bin / "btc-policy-node", "--endpoint", f"127.0.0.1:{l.port()}",
                   "--backend", f"127.0.0.1:{backend.server_port}"]
        output = root / "redirected-pairing"
        with output.open("wb") as redirected:
            stopped = subprocess.run(command, stdout=redirected, stderr=subprocess.PIPE,
                                     input=b"fixture:password\n", env={}, timeout=5)
        c.insist(stopped.returncode == 1 and not output.stat().st_size and b"pairing output requires" in stopped.stderr,
                 "a guardian wrote its pairing code to a regular file")
        overlong = subprocess.run(command, input=b"fixture:" + b"p" * 4089 + b"\n", env={},
                                  capture_output=True, timeout=5)
        c.insist(overlong.returncode == 1 and not overlong.stdout and b"could not read" in overlong.stderr,
                 "a guardian accepted a host secret line over 4096 bytes")
        malformed = subprocess.run([bin / "btc-policy-node", "--endpoint", f"127.0.0.1:{l.port()}",
                                    "--backend", "localhost:1"], input=b"fixture:password\n", env={},
                                   capture_output=True, timeout=5)
        c.insist(malformed.returncode == 1 and b"invalid chain backend RPC socket address" in malformed.stderr,
                 "a backend host name passed host input validation")
        auth = {"rpc_addr": f"{l.HOST}:{backend.server_port}", "auth": "dGVzdDpwYXNzd29yZA=="}
        named_listener(root, bin, auth)
        locked_setup_header(root, bin, auth)
        *ports, escape_port = l.available_ports(6)
        escape_endpoint = f"{l.HOST}:{escape_port}"
        escape_operator = {"endpoint": escape_endpoint, "recipient": 7}
        escape_secret = c.secret(inventory).hex()
        vault = c.create(root, inventory, backends=[auth] * 5, listen_ports=ports,
                         escape_operator=escape_operator,
                         spawn=l.guardians(root, bin / "btc-policy-node", inventory, escape=escape_secret))
        for member in vault.members:
            stack.enter_context(member)
        pins = [wire.code_parts(member.code)[1:] for member in vault.members]
        c.insist(len({key for key, _ in pins}) == len({secret for _, secret in pins}) == 5,
                 "two guardians displayed the same setup key or pairing secret")
        l.attach(vault, backend)
        index, configuration, guardian = next(c.startups(vault))
        c.insist(resource.prlimit(guardian.process.pid, resource.RLIMIT_CORE) == (0, 0),
                 "the guardian allowed core dumps during setup")
        warnings = os.read(guardian.process.stderr.fileno(), 4096)
        c.insist(warnings.count(l.WEAK_COST_WARNING) == 1, "weak PIN digest cost was not announced")
        client = guardian.setup
        port = vault.configs[index][0]["listen_port"]
        pair = {"protocol_version": 5, "secret": client.secret, "coordinator_auth_pubkey": c.public(vault.coordinator).hex()}
        c.insist(client.pair()["signing_pubkey"] == guardian.signing_pubkey, "repeated pairing changed the bundle")
        c.insist(client.request("pair", pair | {"protocol_version": 4}, expect=422)[1] == {"error": "protocol-version"},
                 "wrong pairing protocol version was admitted")
        stranger = wire.Client(guardian.code, c.secret(inventory))
        c.insist(stranger.request("pair", pair | {"coordinator_auth_pubkey": c.public(stranger.auth).hex()}, expect=422)[1]
                 == {"error": "paired"}, "another coordinator claimed a paired guardian")
        try:
            client.request("pair", pair | {"secret": "00" * 16})
            raise ValueError("wrong pairing secret was answered")
        except (http.client.RemoteDisconnected, ConnectionResetError):
            pass
        for ctx in (t.context(), stranger.context, wire.identity(bytes(32), vault.coordinator),
                    wire.identity(client.tls_key, vault.coordinator, t.COORDINATOR),
                    wire.identity(client.tls_key, vault.coordinator, t.CHANNEL)):
            host = client.connection(ctx)
            host.connect()
            host.sock.sendall(b"POST /setup/prepare HTTP/1.1\r\nContent-Type: application/json\r\nContent-Length: 1024\r\n\r\n")
            host.sock.settimeout(2)
            c.insist(host.sock.recv(1) == b"", "unauthorized setup request received a response or waited for the body")
            host.close()
        for route, size in (("pair", 4096), ("start", 4096), ("prepare", 16384), ("endorse", 1048576)):
            body = b"[" + b" " * (size - 2) + b"]"
            bound = t.exchange(client.connection(), "POST", "/setup/" + route, body,
                               {"Content-Type": "application/json"})
            c.insist(bound[0] == 400 and json.loads(bound[1]) == {"error": "malformed"},
                     f"a setup body exactly at its bound was not decoded: {route}")
            answer = t.exchange(client.connection(), "POST", "/setup/" + route, b"", {
                "Content-Type": "application/json", "Content-Length": str(size + 1)})
            c.insist(answer[0] == 413 and json.loads(answer[1]) == {"error": "too-large"},
                     f"{route} did not enforce the length before reading the body")
        status, _ = t.exchange(client.connection(), "GET", "/setup/start", b"", {})
        c.insist(status == 405, "setup checked route headers before the method")
        start_body = json.dumps({"attempt": wire.attempt()}).encode()
        content_length = f"Content-Length: {len(start_body)}\r\n".encode()
        json_type = b"Content-Type: application/json\r\n"
        for route, headers, status in (
                ("absent", b"X-Test: " + b"x" * 16384 + b"\r\n", 400),
                ("absent", b"X-Test: value\x01\r\n", 400),
                ("start", json_type + json_type + content_length, 400),
                ("start", json_type + content_length + content_length, 400),
                ("start", b"Content-Type: application/\tjson\r\n" + content_length, 400),
                ("start", json_type + content_length + b"X-Test: value\tvalue\r\n", 400),
                ("start", b"Content-Type:\tapplication/json\t\r\n" + content_length, 422)):
            with closing(client.connection()) as host:
                host.connect()
                host.sock.sendall(f"POST /setup/{route} HTTP/1.1\r\n".encode() + headers + b"\r\n" + start_body)
                response = http.client.HTTPResponse(host.sock)
                response.begin()
                c.insist(response.status == status and json.loads(response.read()) ==
                         {"error": "malformed" if status == 400 else "attempt"},
                         "setup did not enforce header whitespace, uniqueness and byte rules")
        entered, release = threading.Event(), threading.Event()
        c.insist(client.start(wire.attempt(), expect=422) == {"error": "attempt"},
                 "guardian accepted a start before preparation")

        with closing(client.connection()) as short:
            short.connect()
            short.sock.settimeout(3)
            short.sock.sendall(b"POST /setup/prepare HTTP/1.1\r\nContent-Type: application/json\r\n"
                               b"Content-Length: 64\r\n\r\n{")
            socket.socket.shutdown(short.sock, socket.SHUT_WR)
            response = http.client.HTTPResponse(short.sock)
            response.begin()
            c.insist(response.status == 400 and json.loads(response.read()) == {"error": "malformed"},
                     "a setup body cut short by the sender was not malformed")

        def hold_backend():
            entered.set()
            release.wait(10)

        backend.on_call = hold_backend
        with ThreadPoolExecutor(max_workers=1) as work:
            in_flight = wire.attempt()
            preparing = work.submit(client.prepare, configuration, vault.pins, in_flight)
            try:
                c.insist(entered.wait(5), "prepare did not reach the backend")
                c.insist(client.start(in_flight, expect=503) == {"error": "busy"},
                         "two authenticated setup requests used one worker")
                c.insist(client.request("start", {}, expect=400)[1] == {"error": "malformed"},
                         "a malformed body reached the busy check")
            finally:
                del backend.on_call
                release.set()
            c.insist(preparing.result() == {"ready": in_flight}, "a busy refusal changed preparation")
        # A malformed earlier step cannot clear an existing preparation.
        attempt = wire.attempt()
        c.insist(client.prepare(configuration, vault.pins, attempt) == {"ready": attempt}, "valid preparation refused")
        c.insist(client.start(in_flight, expect=422) == {"error": "attempt"},
                 "guardian accepted an earlier preparation's attempt")
        for malformed in ({}, {"attempt": attempt, "extra": ""}, {"attempt": "a" * 63}):
            c.insist(client.request("start", malformed, expect=400)[1] == {"error": "malformed"},
                     "a malformed start reached the state machine")
        bad = ({"check": "00" * 32}, {"endorsements": ["00"] * 5}, {"read_credential": "42" * 32},
               {"normal_pin": "x" * 64}, {"normal_pin": vault.pins[1].decode()})
        words = ("check", "endorsement", "read-credential", "pins", "pins")
        for change, word in zip(bad, words, strict=True):
            c.insist(client.prepare(configuration, vault.pins, attempt, expect=422, **change) == {"error": word},
                     f"preparation did not refuse {word}")
            c.insist(client.start(attempt, expect=422) == {"error": "attempt"}, "a refused preparation left the old attempt active")
            client.prepare(configuration, vault.pins, attempt)
        for network in ("main", "signet"):
            backend.chain = network
            c.insist(client.prepare(configuration, vault.pins, attempt, expect=422) == {"error": "backend"},
                     "guardian prepared against another network")
            c.insist(client.start(attempt, expect=422) == {"error": "attempt"}, "a backend refusal left the old attempt active")
        backend.chain = "regtest"
        client.prepare(configuration, vault.pins, attempt)
        retired = ("node_key_salt", "node_key_ops", "node_key_mem_kib", "pin_normal_hash", "pin_duress_hash")
        for field in (*retired, "pin_slots"):
            text = configuration + "\n[[pin_slots]]\n" if field == "pin_slots" else f"{field} = 1\n" + configuration
            c.insist(client.endorse(text, expect=422) == {"error": "configuration"}, "retired key was not refused on endorsement")
        c.insist(client.start(attempt, expect=422) == {"error": "attempt"}, "a refused endorsement left the earlier preparation")
        changes = (("hold_secs", 121), ("duress_delay_secs", 2), ("combine_slack_secs", 181),
                   ("max_commitment_age_secs", 601), ("epsilon_secs", 61), ("delivery_horizon_secs", 61),
                   ("max_attempts", 6))
        order = dict.fromkeys(c.TOP_KEYS)
        for key, value in changes:
            parsed = wire.unsigned(configuration)
            before, tail = parsed.split("\n[pin_attempt_budget]", 1)
            if key not in order:
                changed = before + "\n[pin_attempt_budget]" + tail.replace("max_attempts = 5", f"max_attempts = {value}")
            elif re.search(rf"^{key} = ", before, re.M):
                changed = re.sub(rf"^{key} = .*", f"{key} = {value}", before, flags=re.M) + "\n[pin_attempt_budget]" + tail
            else:
                following = list(order)[list(order).index(key) + 1:]
                marker = next((name for name in following if f"\n{name} = " in before), None)
                if marker:
                    before = before.replace(f"\n{marker} = ", f"\n{key} = {value}\n{marker} = ", 1)
                else:
                    before += f"{key} = {value}\n"
                changed = before + "\n[pin_attempt_budget]" + tail
            client.endorse(changed)
            c.insist(client.prepare(configuration, vault.pins, attempt, expect=422) == {"error": "check"},
                     "a preparation took a configuration it had not endorsed")
        changed = configuration.replace(f'endpoint = "{escape_endpoint}"', f'endpoint = "{l.HOST}:{escape_port % 65535 + 1}"')
        client.endorse(changed)
        client.prepare(changed, vault.pins, attempt)
        c.insist(client.prepare(configuration, vault.pins, attempt, expect=422) == {"error": "check"},
                 "preparation ignored a changed escape operator endpoint")
        foreign = copy.deepcopy(vault.manifest)
        foreign["coordinator_auth_pubkey"] = c.public(stranger.auth).hex()
        old = foreign["manifest_hash"]
        foreign["manifest_hash"] = c.manifest_hash(foreign)
        public_key = c.public(vault.coordinator).hex()
        changed = configuration.replace(public_key, foreign["coordinator_auth_pubkey"])
        changed = changed.replace(old, foreign["manifest_hash"])
        c.insist(public_key not in changed and client.endorse(changed, expect=422) == {"error": "coordinator-key"},
                 "a configuration named a coordinator other than its pairing")
        mainnet_escape(client, guardian, configuration, vault.manifest)
        client.endorse(configuration)
        client.prepare(configuration, vault.pins, attempt)
        # A correct preparation survives a malformed endorsement.
        client.request("endorse", {"configuration": [], "extra": 1}, expect=400)
        c.insist(client.start(attempt) == {"started": attempt}, "malformed request cleared the preparation")
        guardian.serving_line()
        shown = [line for line in guardian.public_lines if line.startswith(b"Check code ")]
        expected = wire.check_code(configuration)
        c.insist(len(shown) >= 2 and shown[0].decode().strip() == f"Check code {expected}" and shown[-1] == shown[0],
                 "guardian did not display the configuration check code at each endorsement")
        c.insist(f"wallet_id {vault.manifest['wallet_id']}\n".encode() in guardian.public_lines and
                 f'expected_manifest_hash = "{vault.manifest["manifest_hash"]}"\n'.encode() in guardian.public_lines,
                 "guardian did not display the vault id and manifest hash")
        for path in ("pair", "endorse", "prepare", "start"):
            c.insist(l.request(port, "POST", "/setup/" + path) == (404, b""), "setup route survived start")
        health = l.read_surface(port, "/healthz")
        c.insist(health["setup_attempt"] == c.tagged("btc-policy/setup-attempt/v0", bytes.fromhex(attempt)).hex(),
                 "serving health reports another attempt")
        guardian.kill()
        with guardian.replacement(root / "replacement") as replaced:
            replaced.pair(vault.coordinator)
            c.insist(replaced.setup.endorse(configuration, expect=422) == {"error": "member"},
                     "a replacement guardian endorsed the lost key's vault")
    print("CNF-174, CNF-175, CNF-177, CNF-192 and CNF-193: live guardian protocol passed")


def mainnet_escape(client, guardian, configuration, manifest):
    """CNF-196: the guardian itself refuses a mainnet configuration with a weak escape wallet and says why on its
    screen. One with a strong escape wallet gets as far as the refusal of this test guardian's network."""
    bare = re.sub(r"\n\[escape_operator\]\n[^\[]*", "\n", wire.unsigned(configuration))
    keys = [c.destination([], 0, testnet=False) for _ in range(4)]
    for weak, form in ((False, k.locked_multisig), (True, k.multisig)):
        sealed = manifest | {"network": "bitcoin", "hot_allowlist": [keys[3].descriptor],
                             "escape_descriptor": form([key.expression for key in keys[:3]])}
        text = bare.replace('network = "regtest"', 'network = "bitcoin"')
        for old, new in ((manifest["escape_descriptor"], sealed["escape_descriptor"]),
                         (*manifest["hot_allowlist"], *sealed["hot_allowlist"]),
                         (manifest["manifest_hash"], c.manifest_hash(sealed))):
            text = text.replace(old, new)
        answer = client.endorse(text, expect=422)
        shown = os.read(guardian.process.stderr.fileno(), 65536).decode()
        c.insist((answer == {"error": "configuration"}) is weak and
                 ("mainnet refuses this escape wallet: it can be spent without a relative lock of fourteen days\n" in shown) is weak,
                 f"a guardian answered a {'weak' if weak else 'strong'} mainnet escape wallet with {answer}, and showed {shown!r}")


def wire_deadlines(root, bin, inventory):
    """A scaled body window expires while a valid preparation waits for Core."""
    body_millis = 1200
    with ExitStack() as group:
        backend = group.enter_context(http.server.ThreadingHTTPServer((l.HOST, 0), l.Fake))
        group.enter_context(l.backend_running(backend))
        auth = {"rpc_addr": f"{l.HOST}:{backend.server_port}", "auth": "dGVzdDpwYXNzd29yZA=="}
        vault = c.create(root, inventory, backends=[auth] * 5, listen_ports=l.available_ports(5),
                         spawn=l.guardians(root, bin / "btc-policy-node", inventory,
                                           held=range(5), body_millis=body_millis))
        for member in vault.members:
            group.enter_context(member)
        _, configuration, guardian = next(c.startups(vault))
        client = guardian.setup
        with closing(client.connection(t.context())) as stalled:
            stalled.connect()
            stalled.sock.settimeout(5)
            stalled.sock.sendall(b"POST /setup/pair HTTP/1.1\r\nContent-Type: application/json\r\n"
                                 b"Content-Length: 32\r\n\r\n{")
            c.insist(client.start(wire.attempt(), expect=422) == {"error": "attempt"},
                     "an incomplete unauthenticated request held the setup permit")
            response = http.client.HTTPResponse(stalled.sock)
            response.begin()
            c.insist(response.status == 408 and json.loads(response.read()) == {"error": "timeout"},
                     "a setup body stalled past its deadline without the timeout reply")
        backend.on_call = lambda: sleep((body_millis + 300) / 1000)
        attempt = wire.attempt()
        c.insist(client.prepare(configuration, vault.pins, attempt) == {"ready": attempt},
                 "a preparation outlasting the body window could not return ready")


def memlock_setup(root, bin, inventory):
    """Run the installed programs with production PIN costs and the ordinary Linux lock limit."""
    c.insist(os.geteuid() != 0 and resource.getrlimit(resource.RLIMIT_MEMLOCK) == (8388608, 8388608),
             "the setup memory limit fixture did not run as an ordinary user")
    effective = next(line.split()[1] for line in Path("/proc/self/status").read_text().splitlines()
                     if line.startswith("CapEff:"))
    c.insist(int(effective, 16) == 0, "the setup memory limit fixture had capabilities")
    with k.ceremony(root, bin / "btc-policy-node", bin / "btc-policy-operator", inventory,
                    ports=l.available_ports(3), backends=["127.0.0.1:8332"] * 3, hosts=["127.0.0.1"] * 3,
                    flags=(), pins=(b'test "Normal"', "test \\ Duress π".encode())) as vault:
        c.insist(len(vault.manifest["nodes"]) == 3, "setup under the ordinary locked-memory limit failed")


def coordinator(root, bin, inventory):
    operator = bin / "btc-policy-operator"
    key = root / "key"
    made = k.run([operator, "key", "new", "--out", key], cwd=root)
    c.insist(b"disables Normal spending" in made.stderr and b"Back it up separately" in made.stderr,
             "key new omitted the Normal path or separate backup warning")
    read, writer = os.pipe()
    try:
        os.write(writer, b"{")
        output = root / "blocked-input"
        with subprocess.Popen([operator, "setup", "--key", key, "--input", f"/proc/self/fd/{read}",
                               "--out", output], env={}, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, pass_fds=(read,)) as child:
            try:
                pending = array("i", [1])
                until = monotonic() + 10
                while pending[0] and monotonic() < until:
                    fcntl.ioctl(read, termios.FIONREAD, pending, True)
                    sleep(0.01)
                c.insist(not pending[0], "the coordinator did not read from the input pipe")
                child.send_signal(signal.SIGTERM)
                _, err = child.communicate(timeout=5)
                c.insist(child.returncode == 1 and b"setup interrupted" in err and b"Setup started no guardian" in err
                         and not output.exists(), "an interrupted setup input did not report that nothing started")
            finally:
                if child.poll() is None:
                    child.kill()
    finally:
        os.close(read)
        os.close(writer)
    public = c.public(bytes.fromhex(key.read_text())).hex()
    keys = [c.HeldKey(c.held_parent(inventory)) for _ in range(3)]
    user, *cold = [c.public(c.secret(inventory)).hex() for _ in range(4)]
    escape = c.destination(inventory, k.POLICY["max_derivation_index"])
    hot = c.destination(inventory, k.POLICY["max_derivation_index"])
    pins = [b"13769721", b"91842367"]
    typed = b"yes\nyes\n" + b"".join((pin + b"\n") * 2 for pin in pins)
    spec = dict(network="regtest", user_pubkey=user, recovery_pubkeys=cold, recovery_timelock=c.RECOVERY_LOCK,
                coordinator_auth_pubkey=public, escape_descriptor=escape.descriptor, hot_allowlist=[hot.descriptor],
                policy=dict(k.POLICY))

    def run(name, change=None, answer=typed, umask=-1, vary=None, exists=False, parent=None, terminal=False):
        output = (parent or root) / name
        if exists:
            output.mkdir()
        with ExitStack() as stack:
            peers = [stack.enter_context(wire.Stub(held, change=change)) for held in keys]
            source = copy.deepcopy(spec) | {"guardians": [peer.code for peer in peers]}
            if vary is not None:
                vary(source, peers)
            if terminal:
                result = terminal_pins(operator, root, key, output, source, pins, interrupt=terminal == "interrupt")
            else:
                result = k.setup_run(operator, root, key, output, source, answer, umask=umask)
            c.insist(all(peer.code.encode() not in result.stdout + result.stderr for peer in peers),
                     "coordinator printed a pairing code")
        return output, result, peers

    out, result, peers = run("exists", exists=True)
    c.insist(result.returncode == 1 and all(not peer.calls for peer in peers), "existing output did not refuse before pairing")
    shared = root / "shared"
    shared.mkdir()
    shared.chmod(0o770)
    out, result, peers = run("out", parent=shared)
    c.insist(result.returncode == 1 and not out.exists() and all(not peer.calls for peer in peers),
             "a group-writable setup parent was not refused")
    with ExitStack() as group:
        peers = [group.enter_context(wire.Stub(held)) for held in keys]
        source = spec | {"read_auth": True, "guardians": [peer.code for peer in peers]}
        out = root / "read-parent"
        result = k.setup_run(operator, root, key, out, source, typed, bearer_file=shared / "bearers",
                             flags=("--allow-shared-parent",))
        c.insist(result.returncode == 1 and b"--allow-shared-parent does not cover the read credential parent" in result.stderr
                 and b"writable by group or other" in result.stderr and not out.exists()
                 and all(not peer.calls for peer in peers), "a group-writable read credential parent reached pairing")
    directory, env = modeless_parent(root)
    with ExitStack() as group:
        peers = [group.enter_context(wire.Stub(held)) for held in keys]
        source = spec | {"read_auth": True, "guardians": [peer.code for peer in peers]}
        out = root / "modeless-credential"
        result = k.setup_run(operator, root, key, out, source, typed, bearer_file=directory / "bearers",
                             flags=("--allow-shared-parent",), env=env)
        c.insist(result.returncode == 1 and b"keeps no meaningful mode bits" not in result.stderr
                 and b"is on a filesystem with no meaningful mode bits" in result.stderr
                 and b"--allow-shared-parent does not cover the read credential parent" in result.stderr
                 and not out.exists() and all(not peer.calls for peer in peers),
                 "the flag admitted a mode-less read credential parent")
    for name, edit in (("read_auth", lambda source, _: source.update(read_auth="true")),
                       ("unknown", lambda source, _: source["policy"].update(credential="synthetic")),
                       ("coordinator", lambda source, _: source.update(coordinator_auth_pubkey=user))):
        out, result, peers = run(name, vary=edit)
        c.insist(result.returncode == 1 and not out.exists() and all(not peer.calls for peer in peers),
                 f"invalid setup input reached pairing: {name}")
    out, result, peers = run("unconfirmed-lock", answer=b"no\n")
    c.insist(result.returncode == 1 and all(not peer.calls for peer in peers),
             "a guardian was paired before the timelock confirmation")

    def wrong_parent(peer, route, body):
        if route != "pair":
            return NotImplemented
        status, bundle = peer.answer(route, body)
        different = next(held for held in keys if held != peer.held)
        return status, bundle | {"parent_pubkey": different.parent_pubkey}

    out, result, peers = run("wrong-parent", change=wrong_parent)
    c.insist(result.returncode == 1 and not out.exists() and all("endorse" not in peer.calls for peer in peers),
             "setup accepted a parent that derives a different signing key without a wallet policy")

    with closing(socket.socket()) as silent:
        silent.bind(("127.0.0.1", 0))
        silent.listen(8)

        def fallback(source, peers):
            prefix, _ = peers[0].code.rsplit("/", 1)
            prefix = prefix.replace("btcpolicy1/", f"btcpolicy1/127.0.0.1:{silent.getsockname()[1]},", 1)
            source["guardians"][0] = prefix + "/" + c.sha256(prefix.encode()).hex()[:8]

        out, result, peers = run("silent-first", vary=fallback)
        c.insist(result.returncode == 0 and all(peer.started for peer in peers),
                 "a silent first endpoint prevented the guardian from answering on its second endpoint")
    out, result, peers = run("budget", vary=lambda source, _: source.update(
        pin_attempt_budget={"max_attempts": 7, "backoff_schedule": [0, 30]}))
    c.insist(result.returncode == 0, f"setup did not write the budget set: {result.stderr[-750:]!r}")
    c.insist("\nmax_attempts = 7\nwindow_secs = 3600\nbackoff_schedule = [0, 30]\n" in
             (out / "sealed/configuration.toml").read_text(), "the requested budget block")
    for hold, left in ((120, "0 h 01 min 00 s"), (30, "0 h 00 min 00 s"), (21600, None)):
        out, result, peers = run(f"hold-{hold}", answer=b"yes\nno\n", vary=lambda source, _: source["policy"].update(
            hold_secs=hold, epsilon_secs=60, duress_delay_secs=21600, max_commitment_age_secs=40000))
        asked = b"is below duress_delay_secs 21600 (6 h 00 min 00 s)" in result.stderr
        shown = f"What remains of it is {left}.\nType yes to go on:\n".encode() in result.stderr
        c.insist(result.returncode == 1 and asked == shown == (left is not None)
                 and all(peer.calls == ([] if asked else ["pair", "endorse"]) for peer in peers),
                 f"the question about a Hold of {hold} s below the duress delay: {[peer.calls for peer in peers]}, {result.stderr[-400:]!r}")
    for wait in ("hold_secs", "duress_delay_secs"):
        def omit(source, _):
            source["policy"] = {key: value for key, value in source["policy"].items() if key != wait}
            source["policy"]["max_commitment_age_secs"] = 40000
        # Without the delay the fixture's Hold of 120 seconds is below it, and setup asks about that first.
        out, result, peers = run(wait, vary=omit, answer=b"yes\n" * (wait == "duress_delay_secs") + typed)
        c.insist(result.returncode == 0 and f"\n{wait} = 21600\n" in (out / "sealed/configuration.toml").read_text(),
                 f"a left-out wait is not six hours: {wait}")
    locked = c.checksum(f"sh(wsh(and_v(v:older(65536),pk({escape.expression}))))")
    out, result, peers = run("terminal", terminal=True, vary=lambda source, _: source.update(escape_descriptor=locked))
    c.insist(result.returncode == 0 and all(peer.started for peer in peers), "setup with its terminal prompts failed")
    c.insist(b"Escape older(65536) enforces no wait by consensus" in result.stderr,
             "the escape lock display did not mask the unused sequence bits")
    out, result, _ = run("terminal-interrupt", terminal="interrupt")
    c.insist(result.returncode == 1 and b"setup interrupted" in result.stderr and
             b"Setup started no guardian" in result.stderr and not out.exists(),
             "interrupting PIN entry did not stop setup before publication")
    out, result, peers = run("bad-signature", change=lambda _, route, __:
                             (200, {"endorsement": "00"}) if route == "endorse" else NotImplemented)
    c.insist(result.returncode == 1 and not out.exists() and b"endorsement did not verify" in result.stderr
             and b"Normal PIN\n" not in result.stderr, "a bad endorsement reached PIN input")
    for name, typed_pin in (("unconfirmed", b"yes\nno\n"), ("mismatch", b"yes\nyes\none\ntwo\n"),
                            ("equal", b"yes\nyes\none\none\none\none\n"), ("empty", b"yes\nyes\n\n"),
                            ("long", b"yes\nyes\n" + b"x" * 64 + b"\n")):
        out, result, peers = run(name, answer=typed_pin)
        c.insist(result.returncode == 1 and not out.exists() and all(peer.calls == ["pair", "endorse"] for peer in peers),
                 f"the PIN input gate failed for {name}")
        if name == "unconfirmed":
            c.insist(b"Normal PIN\n" not in result.stderr, "coordinator asked for a PIN before the comparison")
    for route in ("pair", "endorse", "prepare"):
        for target in keys:
            def refusal(peer, seen, _):
                return (422, {"error": "configuration"}) if seen == route and peer.held == target else NotImplemented
            out, result, peers = run("refuse", change=refusal)
            c.insist(result.returncode == 1 and not out.exists() and all("start" not in peer.calls for peer in peers),
                     f"a refused {route} started a partial federation or wrote artifacts")
    for mask, took_start in ((0, True), (0o777, False)):
        lost = []

        def lose_start(peer, route, body):
            if route == "start" and peer.held == keys[0] and not lost:
                lost.append(route)
                if took_start:
                    peer.answer(route, body)
                return b"HTTP/1.1 200 OK\r\n"
            return NotImplemented

        out, result, peers = run(f"complete-{mask}", change=lose_start, umask=mask)
        if mask:
            c.insist(result.returncode == 0, "setup file mode depends on umask")
        c.insist(result.returncode == 0 and b"Vault ready" in result.stdout and all(peer.started for peer in peers),
                 f"setup did not observe all guardians: {result.stderr[-650:]!r}")
        for path in (out, *out.rglob("*")):
            c.insist(path.stat().st_mode & 0o777 == (0o700 if path.is_dir() else 0o600), "setup file mode depends on umask")
        c.scan_evidence(out, [*pins, *(bytes.fromhex(peer.secret) for peer in peers), *inventory])
        c.insist(b"turns duress into theft" in result.stderr and b"turns duress into theft" not in result.stdout,
                 "the custody warning was not sent to standard error")
        evidence = (out / "record/independence.txt").read_text()
        c.insist(user in evidence and all(key in evidence for key in cold), "independence.txt lacks a compared key")
    out, result, peers = run("different-attempt", change=lambda _, route, __:
                              (422, {"error": "attempt"}) if route == "start" else NotImplemented)
    c.insist(result.returncode == 1 and b"Another setup run reached a guardian" in result.stderr and
             b"only if no other run has said that the vault is ready" in result.stderr and (out / "sealed").is_dir(),
             "another attempt did not give the conditional stop instruction")
    already_serving = wire.attempt()

    def overtaken(peer, route, body):
        if route != "prepare":
            return NotImplemented
        answer = peer.answer(route, body)
        peer.started = already_serving
        peer.refuse_setup = True
        return answer

    out, result, peers = run("already-serving", change=overtaken)
    c.insist(result.returncode == 1 and b"Another setup run reached a guardian" in result.stderr
             and b"only if no other run has said that the vault is ready" in result.stderr
             and b"Setup started no guardian" not in result.stderr and all("start" not in peer.calls for peer in peers),
             "health did not identify a completed setup that refused every setup handshake")

    out, result, peers = run("bad-start", change=lambda _, route, __:
                              (400, {"error": "malformed"}) if route == "start" else NotImplemented)
    c.insist(result.returncode == 1 and b"/setup/start refused (malformed)" in result.stderr and
             all(peer.calls.count("start") == 1 for peer in peers), "a terminal start refusal was hidden or retried")

    rival_pins = [b"41768422", b"28361518"]
    preferred = {held: (pins if index else rival_pins)[0].decode() for index, held in enumerate(keys)}
    ready = {held: threading.Barrier(2, timeout=15) for held in keys}
    accepted = {}

    def split(peer, route, body):
        if route == "prepare":
            if body["normal_pin"] == preferred[peer.held]:
                accepted[peer.held] = body["attempt"]
            ready[peer.held].wait()
            peer.prepared = accepted[peer.held]
            return 200, {"ready": body["attempt"]}
        return NotImplemented

    with ExitStack() as group, ThreadPoolExecutor(max_workers=2) as executor:
        peers = [group.enter_context(wire.Stub(held, change=split)) for held in keys]
        source = copy.deepcopy(spec) | {"guardians": [peer.code for peer in peers]}
        tasks = [executor.submit(k.setup_run, operator, root, key, root / f"racing-{i}", source,
                                b"yes\nyes\n" + b"".join((pin + b"\n") * 2 for pin in pair))
                 for i, pair in enumerate((pins, rival_pins))]
        results = [task.result() for task in tasks]
        c.insist(len({peer.started for peer in peers}) == 2 and all(peer.started for peer in peers)
                 and all(result.returncode == 1 and b"Another setup run reached a guardian" in result.stderr
                         for result in results), "both attempts did not refuse a split federation")
    print("CNF-82, CNF-83, CNF-84, CNF-194 and CNF-195: coordinator setup passed")


def interruption(root, operator, key, keys, spec, typed, host):
    for sent in (False, True):
        received = threading.Event()
        release = threading.Event()

        def suspend(peer, route, body):
            if not sent and route == "prepare":
                answer = peer.answer(route, body)
                peer.refuse_connections = True
                return answer
            if sent and route == "start":
                received.set()
                release.wait(15)
                return None
            return NotImplemented

        with ExitStack() as group:
            peers = [group.enter_context(wire.Stub(held, change=suspend, host=host)) for held in keys]
            source = spec | {"guardians": [peer.code for peer in peers]}
            output = root / f"interrupted-{sent}"
            bearer = root / f"bearers-{sent}"
            file, fd = group.enter_context(wire.memory_input(c.dump(source).encode()))
            with subprocess.Popen([operator, "setup", "--key", key, "--input", file, "--out", output,
                                   "--read-credential-out", bearer],
                                  env={}, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  pass_fds=(fd,)) as child:
                try:
                    child.stdin.write(typed)
                    child.stdin.flush()
                    if sent:
                        c.insist(received.wait(15), "fixture did not receive a start")
                        before = b""
                    else:
                        before = b""
                        prompt = b"/setup/start and /healthz"
                        until = monotonic() + 15
                        while prompt not in before:
                            ready = select.select([child.stderr], [], [], max(0, until - monotonic()))[0]
                            c.insist(ready, "fixture did not enter the start phase")
                            chunk = os.read(child.stderr.fileno(), 4096)
                            c.insist(chunk, "setup ended before entering the start phase")
                            before += chunk
                    child.send_signal(signal.SIGTERM if sent else signal.SIGINT)
                    out, err = child.communicate(timeout=15)
                    err = before + err
                    advice = b"Stop every guardian" if sent else b"Setup started no guardian"
                    c.insist(child.returncode == 1 and b"setup interrupted" in err and advice in err and
                             b"Do not fund this set" in err and b"Vault ready" not in out,
                             "the interrupted coordinator gave the wrong instructions for its start phase")
                    if sent:
                        c.insist(b"only if no other run has said that the vault is ready" in err,
                                 "an interrupted start omitted the condition on stopping guardians")
                    c.insist(bearer.is_file() and (output / "sealed").is_dir()
                             and os.fsencode(output / "sealed") in err and os.fsencode(bearer) in err,
                             "an interrupted setup did not name both artifacts for removal")
                    if not sent:
                        c.insist(b"Stop every guardian" not in err and all("start" not in peer.calls for peer in peers),
                                 "a failed connection counted as a sent start")
                finally:
                    release.set()
                    if child.poll() is None:
                        child.kill()


def routable_interruption(root, bin, inventory):
    host = "192.0.2.71"
    subprocess.run(["ip", "link", "set", "lo", "up"], check=True)
    subprocess.run(["ip", "address", "add", f"{host}/32", "dev", "lo"], check=True)
    operator = bin / "btc-policy-operator"
    key = root / "key"
    public = k.run([operator, "key", "new", "--out", key], cwd=root).stdout.split()[1].decode()
    keys = [c.HeldKey(c.held_parent(inventory)) for _ in range(3)]
    user, *cold = [c.public(c.secret(inventory)).hex() for _ in range(4)]
    escape, hot = (c.destination(inventory, k.POLICY["max_derivation_index"]).descriptor for _ in range(2))
    spec = dict(network="regtest", user_pubkey=user, recovery_pubkeys=cold, recovery_timelock=c.RECOVERY_LOCK,
                coordinator_auth_pubkey=public, escape_descriptor=escape, hot_allowlist=[hot], policy=k.POLICY,
                read_auth=True)
    interruption(root, operator, key, keys, spec, b"yes\nyes\n1234\n1234\n5678\n5678\n", host)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, default=l.BIN)
    checks = {"real": real_node, "coordinator": coordinator, "deadlines": wire_deadlines,
              "memlock": memlock_setup, "routable-interruption": routable_interruption}
    parser.add_argument("--only", choices=("vectors", *checks))
    args = parser.parse_args()
    inventory = []
    bin = args.bin.resolve()
    with c.ram_folder("policy-setup-") as root, l.stopping_guardians():
        if args.only in (None, "vectors"):
            vectors(root, bin)
        if args.only is None:
            command = [sys.executable, "-I", __file__, "--bin", bin, "--only"]
            subprocess.run(["prlimit", "--memlock=8388608", *command, "memlock"], check=True, timeout=180)
            sandbox = Path(__file__).with_name("live-ram.sh")
            subprocess.run(["sh", sandbox, "--net", *command, "routable-interruption"], check=True, timeout=90)
        for name, check in checks.items():
            if args.only is None and name in ("memlock", "routable-interruption"):
                continue
            if args.only in (None, name):
                folder = root / name
                folder.mkdir()
                check(folder, bin, inventory)


if __name__ == "__main__":
    main()
