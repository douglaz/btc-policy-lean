"""Scan native PIN slots and the writable mappings of guardians during setup."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import http.server
from pathlib import Path
import runpy
import secrets
import selectors
import signal
import subprocess
import threading
import sys

def scan_guardian(binary, tools, scan):
    """MAN-17 on a guardian that waits for its endorsement, after its bundle is out. A hardened process
    can be read only with the capability that this run has in a user namespace of its own."""
    lifecycle = runpy.run_path(str(Path(__file__).with_name("lifecycle.py")))
    parent = secrets.token_bytes(31) + b"\1"
    middle, signing = tools["guardian_steps"](parent)
    # libsecp256k1 keeps a scalar as four little-endian words, so its copies read backwards.
    patterns = {name: [value, value[::-1], value.hex().encode()] for name, value in (
        ("parent secret", parent), ("first child key", middle), ("signing key", signing),
        ("channel key", tools["channel_scalar"](signing)))}
    with tools["ram_folder"]("btc-policy-heap-") as root, http.server.ThreadingHTTPServer(
            ("127.0.0.1", 0), lifecycle["Fake"]) as backend, lifecycle["backend_running"](backend):
        auth = {"rpc_addr": f"127.0.0.1:{backend.server_port}", "auth": "dGVzdDpwYXNzd29yZA=="}
        with lifecycle["HeldGuardian"](root / "guardian", parent, endpoints=[f"127.0.0.1:{lifecycle['port']()}"],
                                       backend=auth, binary=binary, test=binary) as guardian:
            scalar = tools["sha256"](b"setup heap fixture")
            if guardian.pair(scalar)["parent_pubkey"] != tools["public"](parent).hex():
                raise ValueError("key heap: the guardian published another parent public key")
            locked = set()
            found, mappings = scan(guardian.process.pid, patterns, locked, flags=("lo", "dd"))
    if "parent secret" in found | locked:
        raise ValueError("key heap: the parent secret outlived the bundle")
    if "first child key" in found | locked:
        raise ValueError("key heap: the first child key outlived the bundle")
    if found or locked != {"signing key", "channel key"}:
        raise ValueError(f"key heap: after the bundle, outside key mappings {sorted(found)}, inside {sorted(locked)}")
    print(f"key heap: a guardian with its bundle out holds its signing and channel keys in locked pages only, and "
          f"neither the parent secret nor the first child key, in {mappings} writable mappings")



def live_pins(pid, pins, scan, role):
    needles = {f"PIN {position}": [pin] for position, pin in enumerate(pins)}
    locked = set()
    found, _ = scan(pid, needles, locked, flags=("lo", "dd"))
    if found or locked != needles.keys():
        if role == "coordinator":
            raise ValueError("key heap: live coordinator PINs are not exclusively in locked mappings")
        raise ValueError("key heap: live guardian PINs are not exclusively in locked mappings")


def scan_coordinator(binary, scan):
    from setup_checks import c, k, wire

    preparing, release = threading.Event(), threading.Event()
    starting, finish = threading.Event(), threading.Event()

    def hold(peer, route, body):
        if route == "prepare":
            preparing.set()
            release.wait(20)
        if route == "start":
            starting.set()
            finish.wait(20)
        return NotImplemented

    with c.ram_folder("btc-policy-heap-") as root, ExitStack() as group:
        key = root / "key"
        public = k.run([binary, "key", "new", "--out", key], cwd=root).stdout.split()[1].decode()
        peers = [group.enter_context(wire.Stub(c.HeldKey(c.held_parent([])), change=hold)) for _ in range(3)]
        user, *cold = [c.public(c.secret([])).hex() for _ in range(4)]
        escape, hot = (c.destination([], k.POLICY["max_derivation_index"]).descriptor for _ in range(2))
        spec = dict(network="regtest", user_pubkey=user, recovery_pubkeys=cold, recovery_timelock=c.RECOVERY_LOCK,
                    coordinator_auth_pubkey=public, escape_descriptor=escape, hot_allowlist=[hot],
                    policy=k.POLICY, guardians=[peer.code for peer in peers])
        file, fd = group.enter_context(wire.memory_input(c.dump(spec).encode()))
        pins = [secrets.token_hex(24).encode() for _ in range(2)]
        with subprocess.Popen([binary, "setup", "--key", key, "--input", file, "--out", root / "set"],
                              env={}, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              pass_fds=(fd,)) as child:
            try:
                child.stdin.write(b"yes\nyes\n" + b"".join((pin + b"\n") * 2 for pin in pins))
                child.stdin.flush()
                if not preparing.wait(15):
                    raise ValueError("key heap: coordinator did not reach preparation")
                live_pins(child.pid, pins, scan, "coordinator")
                release.set()
                if not starting.wait(15):
                    raise ValueError("key heap: coordinator did not reach start")
                found, _ = scan(child.pid, {"PIN": pins})
                if found:
                    raise ValueError("key heap: a coordinator PIN remains after preparation")
            finally:
                release.set()
                finish.set()
                if child.poll() is None:
                    child.terminate()
                child.communicate(timeout=15)
    print("key heap: live coordinator PINs are exclusively in locked mappings")


def scan_preparation(binary, tools, scan, *, live_only=False):
    lifecycle = runpy.run_path(str(Path(__file__).with_name("lifecycle.py")))
    with ExitStack() as stack:
        root = stack.enter_context(tools["ram_folder"]("btc-policy-heap-"))
        backend = stack.enter_context(http.server.ThreadingHTTPServer(("127.0.0.1", 0), lifecycle["Fake"]))
        stack.enter_context(lifecycle["backend_running"](backend))
        auth = {"rpc_addr": f"127.0.0.1:{backend.server_port}", "auth": "dGVzdDpwYXNzd29yZA=="}
        inventory = []
        vault = tools["create"](root, inventory, backends=[auth] * 5, listen_ports=lifecycle["available_ports"](5),
                                spawn=lifecycle["guardians"](root, binary, inventory))
        for member in vault.members:
            stack.enter_context(member)
        _, configuration, guardian = next(tools["startups"](vault))
        pins = [secrets.token_hex(24).encode() for _ in range(2)]
        entered, release = threading.Event(), threading.Event()

        def hold():
            entered.set()
            release.wait(20)

        backend.on_call = hold
        with ThreadPoolExecutor(max_workers=1) as work:
            pending = work.submit(guardian.setup.prepare, configuration, pins, secrets.token_hex(32))
            try:
                if not entered.wait(10):
                    raise ValueError("key heap: guardian did not reach the preparation backend")
                live_pins(guardian.process.pid, pins, scan, "guardian")
            finally:
                del backend.on_call
                release.set()
            pending.result()
        if live_only:
            return
        for accepted in (True, False):
            pins = [secrets.token_hex(24).encode() for _ in range(2)]
            attempt = secrets.token_hex(32)
            extra = {} if accepted else {"read_credential": secrets.token_hex(32)}
            answer = guardian.setup.prepare(configuration, pins, attempt, expect=200 if accepted else 422, **extra)
            expected = {"ready": attempt} if accepted else {"error": "read-credential"}
            if answer != expected:
                raise ValueError("key heap: preparation did not reach the expected phase")
            locked = set()
            found, _ = scan(guardian.process.pid, {"PIN": pins}, locked)
            if found or locked:
                raise ValueError("key heap: a PIN remains after preparation")
    print("key heap: real guardian cleared PINs after accepted and refused preparation")


def scan_slots(binary, scan):
    verifiers = [secrets.token_bytes(32), secrets.token_bytes(32)]
    needles = {f"slot {index}": [value] for index, value in enumerate(verifiers)}
    with subprocess.Popen([binary, "slot-heap"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env={}) as child:
        try:
            child.stdin.write(b"".join(value.hex().encode() + b"\n" for value in verifiers))
            child.stdin.close()
            with selectors.DefaultSelector() as selector:
                selector.register(child.stdout, selectors.EVENT_READ)
                if not selector.select(timeout=25) or child.stdout.readline() != b"READY\n":
                    raise ValueError("key heap: slot fixture did not load")
            locked = set()
            found, _ = scan(child.pid, needles, locked)
            if found:
                raise ValueError("key heap: a PIN slot verifier is outside locked memory")
            if locked != needles.keys():
                raise ValueError("key heap: the PIN slot verifiers are not both in locked memory")
        finally:
            child.send_signal(signal.SIGTERM)
            child.wait(timeout=5)
    print("key heap: both native slot verifiers are in locked pages")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--guardian", action="store_true")
    mode.add_argument("--prepare", action="store_true")
    mode.add_argument("--slots", action="store_true")
    mode.add_argument("--coordinator-live", action="store_true")
    mode.add_argument("--guardian-live", action="store_true")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    sys.path.insert(0, str(folder))
    tools = runpy.run_path(str(folder / "ceremony.py"))
    scan = runpy.run_path(str(folder / "heap.py"))["scan"]
    try:
        if args.guardian:
            scan_guardian(args.binary.resolve(), tools, scan)
        elif args.prepare or args.guardian_live:
            scan_preparation(args.binary.resolve(), tools, scan, live_only=args.guardian_live)
        elif args.coordinator_live:
            scan_coordinator(args.binary.resolve(), scan)
        else:
            scan_slots(args.binary.resolve(), scan)
            if not args.slots:
                for path, mode in ((args.binary, "--guardian"),
                                   (args.binary.with_name("btc-policy-node"), "--prepare"),
                                   (args.binary.with_name("btc-policy-operator"), "--coordinator-live")):
                    nested = subprocess.run(["unshare", "--user", "--map-root-user", sys.executable, "-I", __file__,
                                             path, mode], capture_output=True, text=True, timeout=90)
                    if nested.returncode != 0:
                        raise ValueError(nested.stderr.strip())
                    print(nested.stdout, end="")
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
