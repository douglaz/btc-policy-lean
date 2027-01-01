"""Scan native PIN slots and the writable mappings of guardians during setup."""
import argparse
from contextlib import ExitStack
import http.server
from pathlib import Path
import runpy
import secrets
import selectors
import signal
import subprocess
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
            found, mappings = scan(guardian.process.pid, patterns, locked)
    if "parent secret" in found | locked:
        raise ValueError("key heap: the parent secret outlived the bundle")
    if "first child key" in found | locked:
        raise ValueError("key heap: the first child key outlived the bundle")
    if found or locked != {"signing key", "channel key"}:
        raise ValueError(f"key heap: after the bundle, unlocked {sorted(found)}, locked {sorted(locked)}")
    print(f"key heap: a guardian with its bundle out holds its signing and channel keys in locked pages only, and "
          f"neither the parent secret nor the first child key, in {mappings} writable mappings")



def scan_preparation(binary, tools, scan):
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
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    tools = runpy.run_path(str(folder / "ceremony.py"))
    scan = runpy.run_path(str(folder / "heap.py"))["scan"]
    try:
        if args.guardian:
            scan_guardian(args.binary.resolve(), tools, scan)
        elif args.prepare:
            scan_preparation(args.binary.resolve(), tools, scan)
        else:
            scan_slots(args.binary.resolve(), scan)
            if not args.slots:
                for path, mode in ((args.binary, "--guardian"), (args.binary.with_name("btc-policy-node"), "--prepare")):
                    nested = subprocess.run(["unshare", "--user", "--map-root-user", sys.executable, "-I", __file__,
                                             path, mode], capture_output=True, text=True, timeout=90)
                    if nested.returncode != 0:
                        raise ValueError(nested.stderr.strip())
                    print(nested.stdout, end="")
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
