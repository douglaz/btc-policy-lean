"""Scan writable mappings after the ceremony's enrollment drops both native keys and both PINs.
The two PIN slots stay held: their verifiers must be in locked pages and nowhere else. A second scan
reads a whole guardian that has published its bundle: of its keys it holds only the signing key and the
channel key, in locked pages, and neither the parent secret nor the first step's child key (MAN-17)."""

import argparse
from hashlib import blake2b
import json
import http.server
from pathlib import Path
import runpy
import secrets
import selectors
import signal
import struct
import subprocess
import sys

from argon2.low_level import Type, hash_secret_raw


WORDS = struct.Struct("<128Q")
WORD_MASK = (1 << 64) - 1


def blamka(a, b):
    return (a + b + 2 * (a & 0xffffffff) * (b & 0xffffffff)) & WORD_MASK


def rotate_right(word, shift):
    return ((word << (64 - shift)) & WORD_MASK) | (word >> shift)


def compress(left, right):
    original = [a ^ b for a, b in zip(left, right, strict=True)]
    words = original.copy()

    def mix(a, b, c, d):
        words[a] = blamka(words[a], words[b])
        words[d] = rotate_right(words[d] ^ words[a], 32)
        words[c] = blamka(words[c], words[d])
        words[b] = rotate_right(words[b] ^ words[c], 24)
        words[a] = blamka(words[a], words[b])
        words[d] = rotate_right(words[d] ^ words[a], 16)
        words[c] = blamka(words[c], words[d])
        words[b] = rotate_right(words[b] ^ words[c], 63)

    rows = [range(start, start + 16) for start in range(0, 128, 16)]
    columns = [[16 * row + offset + half for row in range(8) for half in range(2)]
               for offset in range(0, 16, 2)]
    for line in rows + columns:
        for i in range(4):
            mix(line[i], line[4 + i], line[8 + i], line[12 + i])
        for i in range(4):
            mix(line[i], line[4 + (i + 1) % 4], line[8 + (i + 2) % 4], line[12 + (i + 3) % 4])
    return [a ^ b for a, b in zip(words, original, strict=True)]


def argon_states(password, salt, expected):
    # RFC 9106 H0 and H' for the first two 1 KiB blocks of the single lane.
    framing = struct.pack("<7I", 1, 32, 8, 1, 19, 2, len(password)) + password
    framing += struct.pack("<I", len(salt)) + salt + bytes(8)
    digest = blake2b(framing).digest()
    markers = {framing, digest[:32], digest[32:]}
    blocks = []
    for block in range(2):
        seed = struct.pack("<I", 1024) + digest + struct.pack("<II", block, 0)
        chain = blake2b(seed).digest()
        expanded = bytearray()
        for step in range(31):
            markers.update((chain[:32], chain[32:]))
            if step < 30:
                expanded.extend(chain[:32])
                chain = blake2b(chain).digest()
        expanded.extend(chain)
        blocks.append(WORDS.unpack(expanded))

    # With eight blocks, each slice has two blocks. Slice zero was seeded above.
    # Slice one uses Argon2i addresses. Slices two and three use the previous block.
    zero = (0,) * 128
    address_input = (0, 0, 1, 8, 1, 2, 1) + (0,) * 121
    addresses = compress(zero, compress(zero, address_input))
    for index in range(2, 8):
        prev = blocks[-1]
        random = addresses[index - 2] if index < 4 else prev[0]
        value = random & 0xffffffff
        area = index - 1
        ref = area - 1 - ((area * ((value * value) >> 32)) >> 32)
        filled = compress(prev, blocks[ref])
        blocks.append(filled)
        raw = WORDS.pack(*filled)
        markers.update(raw[offset:offset + 32] for offset in range(0, len(raw), 32))

    # A single lane's final XOR buffer is a copy of its last filled block.
    tail = WORDS.pack(*blocks[-1])
    if blake2b(struct.pack("<I", 32) + tail, digest_size=32).digest() != expected:
        raise ValueError("key heap: independent matrix does not match the reference digest")
    return sorted(markers)


def scan_child(binary, typed, patterns, scan, positive, expected, locked):
    args = [binary, "key-heap"] + (["--positive"] if positive else [])
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, env={}) as child:
        try:
            child.stdin.write(typed)
            child.stdin.close()
            with selectors.DefaultSelector() as selector:
                selector.register(child.stdout, selectors.EVENT_READ)
                if not selector.select(timeout=25):
                    raise ValueError("key heap: child did not enroll")
                ready = child.stdout.readline().decode("ascii").split()
            if len(ready) != 5 or ready[0] != "READY" or ready[1:3] != expected:
                raise ValueError("key heap: child did not report the expected public keys")
            salts = [bytes.fromhex(salt) for salt in ready[3:]]
            return scan(child.pid, patterns(salts), locked)
        finally:
            if child.poll() is None:
                child.terminate()
            try:
                status = child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait()
                raise ValueError("key heap: child resisted termination") from None
            if status != -signal.SIGTERM:
                raise ValueError(f"key heap: node-test exit {status}")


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
    for name in ("parent secret", "first child key"):
        if name in found | locked:
            raise ValueError(f"key heap: the {name} outlived the bundle")
    if found or locked != {"signing key", "channel key"}:
        raise ValueError(f"key heap: after the bundle, unlocked {sorted(found)}, locked {sorted(locked)}")
    print(f"key heap: a guardian with its bundle out holds its signing and channel keys in locked pages only, and "
          f"neither the parent secret nor the first child key, in {mappings} writable mappings")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--guardian", action="store_true", help="scan a whole guardian, inside a user namespace")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    tools = runpy.run_path(str(folder / "ceremony.py"))
    scan = runpy.run_path(str(folder / "heap.py"))["scan"]
    if args.guardian:
        try:
            scan_guardian(args.binary.resolve(), tools, scan)
        except (OSError, ValueError) as error:
            parser.exit(1, f"{error}\n")
        return
    # The draw stands in for the system generator, so the scan knows the scalar it looks for.
    while True:
        parent = secrets.token_bytes(32)
        if 0 < int.from_bytes(parent, "big") < tools["ORDER"]:
            break
    middle, signing = tools["guardian_steps"](parent)
    channel = tools["channel_scalar"](signing)
    public = tools["public"]
    pins = [b"1" + secrets.token_hex(8).encode("ascii"), b"9" + secrets.token_hex(8).encode("ascii")]
    hexed = parent.hex().encode("ascii")
    typed = hexed[:32] + b"\n" + hexed[32:] + b"\n" + b"".join(pin + b"\n" for pin in pins)
    expected = [public(signing).hex(), public(channel).hex()]

    def patterns(salts):
        # Each PIN's Argon2id run under each slot salt, the matching pairs among them.
        states = set()
        for pin in pins:
            for salt in salts:
                digest = hash_secret_raw(pin, salt, 1, 8, 1, 32, Type.ID, version=19)
                states.update(argon_states(pin, salt, digest))
        # A slot's verifier under whichever PIN it holds, for each slot.
        verifiers = {
            f"slot {index} verifier": [tools["tagged"](tools["PIN_VERIFIER_TAG"], salt + hash_secret_raw(
                pin, salt, 1, 8, 1, 32, Type.ID, version=19)) for pin in pins]
            for index, salt in enumerate(salts)
        }
        return {
            "scalar bytes": [parent, hexed[:32], hexed[32:], middle, signing, channel],
            "PIN bytes": pins,
            "Argon2id or BLAKE2b state": sorted(states),
        } | verifiers

    slots = {"slot 0 verifier", "slot 1 verifier"}
    try:
        locked = set()
        found, mappings = scan_child(args.binary.resolve(), typed, patterns, scan, False, expected, locked)
        if found & slots:
            raise ValueError("key heap: a PIN slot verifier is outside locked memory")
        if locked != slots:
            raise ValueError("key heap: the PIN slot verifiers are not both in locked memory")
        if "scalar bytes" in found:
            raise ValueError("key heap: the drawn key or its channel key remains")
        if "PIN bytes" in found:
            raise ValueError("key heap: a PIN remains")
        if found:
            raise ValueError("key heap: Argon2id or BLAKE2b state remains")
        print(f"key heap: {mappings} writable mappings clear of the drawn key, its channel key and both PINs; "
              "both PIN slot verifiers in locked pages only")
        found, mappings = scan_child(args.binary.resolve(), typed, patterns, scan, True, expected, set())
        if found != {"scalar bytes"}:
            raise ValueError("key heap: positive control did not isolate the retained draw")
        print(f"key heap positive control: retained draw detected across {mappings} writable mappings")
        nested = subprocess.run(["unshare", "--user", "--map-root-user", sys.executable, "-I", __file__,
                                 args.binary, "--guardian"], capture_output=True, text=True, timeout=60)
        if nested.returncode != 0:
            raise ValueError(nested.stderr.strip())
        print(nested.stdout, end="")
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
