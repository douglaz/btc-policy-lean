#!/usr/bin/env python3
"""Compare the node KDF with the published vectors and an independent implementation."""

import argparse
import hashlib
import json
from pathlib import Path
import random
import runpy
import subprocess
import tempfile

from argon2.low_level import Type, core, error_to_str, ffi, lib


def reference(password, salt, secret, associated, version, passes, memory, lanes, length):
    output = ffi.new("uint8_t[]", length)
    pwd = ffi.new("uint8_t[]", password)
    salt_bytes = ffi.new("uint8_t[]", salt)
    key = ffi.new("uint8_t[]", secret)
    data = ffi.new("uint8_t[]", associated)
    ctx = ffi.new("argon2_context *", {
        "out": output, "outlen": length,
        "pwd": pwd, "pwdlen": len(password), "salt": salt_bytes, "saltlen": len(salt),
        "secret": key, "secretlen": len(secret), "ad": data, "adlen": len(associated),
        "version": version, "t_cost": passes, "m_cost": memory, "lanes": lanes,
        "threads": lanes,
    })
    status = core(ctx, Type.ID.value)
    if status != lib.ARGON2_OK:
        raise ValueError(error_to_str(status))
    return bytes(ffi.buffer(output, length))


def vectors():
    rng = random.Random(924685)
    settings = [
        (19, 1, 8, 1, 4), (19, 2, 16, 2, 31), (19, 3, 33, 4, 32),
        (19, 2, 97, 3, 64), (19, 1, 73, 2, 65), (19, 2, 113, 2, 96),
        (19, 1, 19, 1, 97), (19, 2, 521, 1, 122), (19, 2, 1041, 2, 256),
        (16, 2, 32, 2, 32), (16, 3, 97, 3, 72), (16, 1, 8, 1, 32),
    ]
    for index, (version, passes, memory, lanes, length) in enumerate(settings):
        password = rng.randbytes(index * 19)
        salt = rng.randbytes(8 + index)
        secret = rng.randbytes(index % 3 * 4)
        associated = rng.randbytes(index % 2 * 7)
        digest = reference(password, salt, secret, associated, version, passes, memory, lanes, length)
        yield {
            "name": f"argon2-cffi-{index}", "password": password.hex(), "salt": salt.hex(),
            "secret": secret.hex(), "associated": associated.hex(), "version": version,
            "passes": passes, "memory": memory, "lanes": lanes, "expected": digest.hex(),
        }
    digest, salt = rng.randbytes(32), rng.randbytes(32)
    stretched = reference(digest, salt, b"", b"", 19, 2, 32, 2, 32)
    tag = hashlib.sha256(b"btc-policy/vault-node/arm-carrier/v0").digest()
    yield {
        "name": "Carrier", "password": digest.hex(), "salt": salt.hex(),
        "secret": "", "associated": "", "version": 19, "passes": 2,
        "memory": 32, "lanes": 2, "expected": stretched.hex(),
        "carrier": hashlib.sha256(tag + tag + stretched).hexdigest(),
    }


def check_scalar_boundaries(binary):
    tools = runpy.run_path(str(Path(__file__).with_name("ceremony.py")))
    order = tools["ORDER"]
    for label, scalar, valid in (
        ("zero", 0, False), ("one", 1, True), ("q-minus-one", order - 1, True),
        ("q", order, False), ("maximum", (1 << 256) - 1, False),
    ):
        raw = scalar.to_bytes(32, "big")
        expected = tools["public"](raw).hex() if valid else "rejected"
        result = subprocess.run([binary, "scalar-check", raw.hex()], check=True, capture_output=True, text=True)
        if result.stdout != expected + "\n" or result.stderr:
            raise ValueError(f"scalar {label}: expected {'acceptance' if valid else 'refusal'}")
    result = subprocess.run([binary, "wipe-constant"], capture_output=True, text=True)
    said = (result.returncode, result.stdout, result.stderr)
    if said != (0, "refused true, kept true\n", "a wipe reached a constant of the program\n"):
        raise ValueError(f"wiped constant: {said}")
    # Every suite runs its guardians as such a node, and none of them may print that line.
    wrapper = runpy.run_path(str(Path(__file__).with_name("lifecycle.py")))["Node"]
    try:
        with wrapper([binary, "wipe-constant"], None) as node:
            node.process.wait(timeout=30)
    except ValueError as error:
        if str(error) != "the node wiped a constant of the program":
            raise
    else:
        raise ValueError("wiped constant: a suite did not see it")
    print("Scalar boundaries: PASS (0, 1, q - 1, q, 2^256 - 1)", flush=True)


def wire_key(protocol_vectors, binary):
    """WIR-33's signing and channel keys from its published parent secret, and MAN-16's redraw."""
    vector = json.loads(protocol_vectors.read_text())["node_key"]
    reference_tools = runpy.run_path(str(Path(__file__).with_name("ceremony.py")))
    parent = bytes.fromhex(vector["parent_secret"])
    scalar = reference_tools["guardian_steps"](parent)[1]
    channel = reference_tools["channel_scalar"](scalar)
    public = reference_tools["public"]
    if (public(parent).hex(), reference_tools["GUARDIAN_CHAIN"].hex(), scalar.hex(), public(scalar).hex(),
            channel.hex(), public(channel).hex()) != tuple(vector[name] for name in (
            "parent_pubkey", "chain_code", "signing_secret", "signing_pubkey", "channel_secret", "channel_pubkey")):
        raise ValueError("WIR-33 independent key vector differs")
    print("WIR-33: independent signing and channel keys match", flush=True)
    native = subprocess.run([binary, "key-vector", vector["parent_secret"]], env={}, check=True,
                            capture_output=True, text=True)
    if native.stderr or native.stdout.splitlines() != [
            vector[name] for name in ("parent_pubkey", "signing_pubkey", "channel_pubkey")]:
        raise ValueError("WIR-33: a native public key differs")
    print("WIR-33: native parent, signing and channel public keys match", flush=True)
    redraw = subprocess.run([binary, "key-redraw"], env={}, capture_output=True, text=True)
    if redraw.returncode != 0 or redraw.stdout != "drawn again after 4 invalid children\n":
        raise ValueError(f"MAN-16 redraw: {redraw.stderr.strip()}")
    print("MAN-16: an invalid child at either step discards the parent secret", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("scratch", type=Path, nargs="?")
    parser.add_argument("--protocol-vectors", type=Path)
    parser.add_argument("--scalar-only", action="store_true")
    args = parser.parse_args()
    if args.scalar_only:
        check_scalar_boundaries(args.binary)
        return
    if args.scratch is None:
        parser.error("scratch directory is required")
    cases = list(vectors())
    if args.protocol_vectors:
        check_scalar_boundaries(args.binary)
        wire_key(args.protocol_vectors, args.binary)
    with tempfile.TemporaryDirectory(dir=args.scratch) as directory:
        path = Path(directory) / "kdf.json"
        path.write_text(json.dumps(cases), encoding="ascii")
        subprocess.run([args.binary, "kdf-vectors", path], check=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from None
