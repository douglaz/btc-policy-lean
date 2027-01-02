#!/usr/bin/env python3
"""Run the installed coordinator and guardians through the setup interface on regtest."""

import argparse
import base64
from dataclasses import dataclass, field
from contextlib import ExitStack
import http.server
import json
import os
from pathlib import Path
import pty
import re
import select
import shutil
import signal
import subprocess
import sys
import termios
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import ceremony_desk
import escape_wallet
import lifecycle as l
import setup_wire as setup
import watch
import watch_queue

BIN = Path(__file__).resolve().parents[2] / ".lake/build/bin"
RETIRED = ("node_key_salt", "node_key_ops", "node_key_mem_kib", "pin_slots", "pin_normal_hash", "pin_duress_hash")
POLICY = {name: c.FIXTURES[name] for name in (
    "max_derivation_index", "hot_max_per_tx", "hot_max_per_window", "hot_window_secs", "refresh_min_interval_secs",
    "refresh_max_feerate", "escape_coverage_pct", "escape_feerate_floor", "policy_version", "hold_secs",
    "max_commitment_age_secs", "duress_delay_secs")} | {"max_msg_bytes": c.MAX_MSG_BYTES}


@dataclass
class Kit:
    sealed: Path
    manifest: dict
    bearer_file: Path | None
    input: dict = field(repr=False)
    guardians: list = field(repr=False)
    pins: tuple = field(repr=False)
    user: bytes = field(repr=False)
    recovery: list = field(repr=False)
    coordinator: bytes = field(repr=False)
    destinations: tuple = field(repr=False)

    def __enter__(self):
        return self

    def __exit__(self, *_):
        for guardian in self.guardians:
            guardian.kill()


def run(args, stdin=b"", cwd=None, expect=0, timeout=120):
    result = subprocess.run([str(a) for a in args], input=stdin, cwd=cwd, env={}, capture_output=True, timeout=timeout)
    c.insist(result.returncode == expect,
             f"{Path(args[0]).name} {args[1]} exited {result.returncode}, not {expect}: {result.stderr.decode()[:300]}")
    return result


class Submission:
    """A submitting command, which goes on watching while the test does. `reply` is what it reported once the
    guardians had answered."""

    def __init__(self, args, stdin, cwd):
        self.lines, self.sent = [], threading.Event()
        self.child = subprocess.Popen([str(a) for a in args], cwd=cwd, env={}, stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.reader = threading.Thread(target=self.follow, daemon=True)
        self.reader.start()
        self.child.stdin.write(stdin.decode())
        self.child.stdin.close()
        watching = self.sent.wait(180) and any(line.startswith("watching ") for line in self.lines)
        if not watching:
            self.kill()
            raise ValueError(f"nothing was submitted: {''.join(self.lines)[-900:]}")
        warned = next(at for at, line in enumerate(self.lines) if "NEVER reissue" in line)
        # The first poll reports right after this line, and that is no part of the answer.
        last = next(at for at, line in enumerate(self.lines) if line.startswith("watching "))
        self.reply = "".join(self.lines[warned + 1:last + 1])

    def follow(self):
        for line in self.child.stderr:
            self.lines.append(line)
            if line.startswith("watching "):
                self.sent.set()
        self.sent.set()

    def end(self, observed=True, seconds=150):
        """Waits for the watch to end. Exit 0 means this vault's Bitcoin Core showed the transaction."""
        status = self.child.wait(timeout=seconds)
        self.reader.join(timeout=10)
        said = self.child.stdout.read() + "".join(self.lines)
        c.insist(status == (0 if observed else 1) and ("observed: " in said) == observed, f"a watch exited {status}: {said[-900:]}")
        return said

    def kill(self, how=signal.SIGKILL):
        self.child.send_signal(how)
        return self.child.wait(timeout=30)


def planned(text):
    """The transaction id of each file that a plan names."""
    return dict(re.findall(r"^(\S+\.psbt) ([0-9a-f]{64})", text, re.M))


# Coins of this many satoshis for each sat/vB of a plan's rate are too few for a standalone Escape that
# covers 95 % of them, and enough for a Hot fee within a tenth of them.
SMALL = 3700


def setup_run(operator, root, key_file, output, spec, typed, *, bearer_file=None, umask=-1, timeout=120, flags=(), env=None):
    """Pairing codes are sent through an inherited anonymous descriptor, never a named input file."""
    with setup.memory_input(c.dump(spec).encode()) as (file, fd):
        args = [operator, "setup", "--key", key_file, "--input", file, "--out", output]
        if bearer_file is not None:
            args += ["--read-credential-out", bearer_file]
        return subprocess.run([*args, *flags], input=typed, env=env or {}, cwd=root, pass_fds=(fd,), capture_output=True,
                              timeout=timeout, umask=umask)


def ceremony(root, node, operator, inventory, *, ports, backends, hosts=("127.0.0.1",) * 5, network="regtest",
             recovery_lock=c.RECOVERY_LOCK, policy=POLICY, escape_operator=None, flags=("--allow-weak-kdf",),
             secrets_for=lambda index: {}, inside=lambda index, folder, command: command, recovery=None, more=(),
             escape_keys=1, escape_form=None, umask=-1, expect=0, pins=None):
    """One coordinator sets up every guardian. Tests without a chain use a local regtest stub."""
    testnet = network != "bitcoin"
    if pins is None:
        pins = (b"1" + c.secret(inventory, 8).hex().encode(), b"9" + c.secret(inventory, 8).hex().encode())
    inventory.extend(pins)
    user = c.secret(inventory)
    key_file = root / "coordinator-key" / "coordinator.key"
    key_file.parent.mkdir(mode=0o700)
    made = run([operator, "key", "new", "--out", key_file], cwd=root).stdout.split()
    coordinator = bytes.fromhex(key_file.read_text())
    inventory.append(coordinator)
    c.insist(made[:2] == [b"pubkey", c.public(coordinator).hex().encode()]
             and key_file.stat().st_mode & 0o777 == 0o600, "key new: wrong public key or mode")
    run([operator, "key", "new", "--out", key_file], cwd=root, expect=1)
    recovery = recovery or [c.secret(inventory) for _ in range(3)]
    escape = [c.destination(inventory, policy["max_derivation_index"], testnet) for _ in range(escape_keys)]
    descriptor = escape[0].descriptor if escape_keys == 1 else (escape_form or multisig)([row.expression for row in escape])
    hot = c.destination(inventory, policy["max_derivation_index"], testnet)
    desk = root / "coordinator"
    desk.mkdir(mode=0o700)
    read_auth = hosts[0] != "127.0.0.1"
    bearers = root / "coordinator-key" / "bearers" if read_auth else None
    with ExitStack() as cleanup, ExitStack() as fixtures:
        if set(backends) == {"127.0.0.1:8332"}:
            backend = fixtures.enter_context(http.server.ThreadingHTTPServer((l.HOST, 0), l.Fake))
            backend.chain = "main" if network == "bitcoin" else network
            fixtures.enter_context(l.backend_running(backend))
            backends = [f"{l.HOST}:{backend.server_port}"] * len(ports)
        guardians = []
        for index, (host, port, backend) in enumerate(zip(hosts, ports, backends, strict=True)):
            folder = root / f"guardian-{index}"
            values = secrets_for(index)
            auth = values.get("auth", base64.b64encode(b"fixture:local").decode())
            guardian = cleanup.enter_context(l.Guardian(node, folder, [f"{host}:{port}", *(() if index else more)],
                {"rpc_addr": backend, "auth": auth}, flags=flags, escape=values.get("credential_hex"),
                wrap=lambda command, index=index, folder=folder: inside(index, folder, command)))
            guardian.spawn_index = index
            inventory.append(bytes.fromhex(setup.code_parts(guardian.code)[2]))
            guardians.append(guardian)
        spec = {"network": network, "user_pubkey": c.public(user).hex(),
                "recovery_pubkeys": [c.public(s).hex() for s in recovery], "recovery_timelock": recovery_lock,
                "coordinator_auth_pubkey": c.public(coordinator).hex(), "escape_descriptor": descriptor,
                "hot_allowlist": [hot.descriptor], "policy": policy, "read_auth": read_auth,
                "guardians": [guardian.code for guardian in guardians]}
        if escape_operator is not None:
            spec["escape_operator"] = escape_operator
        output = desk / "setup"
        typed = b"yes\nyes\n" + b"".join((pin + b"\n") * 2 for pin in pins)
        result = setup_run(operator, desk, key_file, output, spec, typed, bearer_file=bearers, umask=umask)
        c.insist(result.returncode == expect, f"setup exited {result.returncode}, expected {expect}: {result.stderr[-500:]!r}")
        if expect:
            c.insist(not output.exists(), "a refused setup wrote an output folder")
            return result
        sealed = output / "sealed"
        manifest = json.loads((sealed / "manifest.json").read_text())
        c.insist(c.manifest_hash(manifest) == manifest["manifest_hash"] == (sealed / "manifest-hash.txt").read_text().strip(),
                 "the sealed manifest hash differs from the independent encoder's")
        by_endpoint = {guardian.endpoints[0]: guardian for guardian in guardians}
        ordered = [by_endpoint[entry["transport_endpoints"][0]] for entry in manifest["nodes"]]
        for entry, guardian in zip(manifest["nodes"], ordered, strict=True):
            c.verify_endorsement(manifest, entry)
            guardian.signing_pubkey, guardian.channel_pubkey = entry["signing_pubkey"], entry["channel_pubkey"]
        if bearers is not None:
            for row in bearers.read_text().splitlines():
                inventory.append(bytes.fromhex(row.split(" ")[1]))
        c.scan_evidence(desk, inventory)
        cleanup.pop_all()
    return Kit(sealed, manifest, bearers, spec, ordered, pins, user, recovery, coordinator, (*escape, hot))


def multisig(expressions):
    return c.checksum(f"wsh(sortedmulti(2,{','.join(expressions)}))")


def locked_multisig(expressions):
    """Any two of the keys, 14 days after the coin confirmed (`DOM-11`)."""
    return c.checksum(f"wsh(and_v(v:multi(2,{','.join(expressions)}),older(2016)))")


def private(destination):
    """The private side of a test destination's ranged key expression."""
    number = 0
    for char in destination.expression.split("]")[1].split("/")[0]:
        number = number * 58 + c.BASE58.index(char)
    chain_code = number.to_bytes(82, "big")[13:45]
    return c.base58check(bytes.fromhex("04358394") + bytes(9) + chain_code + b"\x00" + destination.scalars[0]) + "/*"


def escape_keys(core, wallet, *destinations, held=(0, 1), form=multisig):
    """A Core descriptor wallet that holds the private side of a sealed escape descriptor: of its one key, or
    of the `held` keys of several in this `form`."""
    keys = [private(row) if place in held else row.expression for place, row in enumerate(destinations)]
    descriptor = form(keys) if destinations[1:] else c.checksum(f"wpkh({keys[0]})")
    core("createwallet", wallet, False, True)
    done = core("importdescriptors", [{"desc": descriptor, "timestamp": "now",
                                       "range": [0, 8], "active": True}], wallet=wallet)
    c.insist(done[0]["success"], "the escape keys were not imported")


def refusals(root, node, operator, inventory):
    for label, flags in (("without-pilot", ()), ("weak-kdf", ("--allow-weak-kdf", "--pilot-mainnet"))):
        case = root / label
        case.mkdir()
        try:
            result = ceremony(case, node, operator, inventory, ports=l.available_ports(5),
                              backends=["127.0.0.1:8332"] * 5, network="bitcoin", flags=flags, expect=1,
                              escape_keys=3, escape_form=locked_multisig)
        except ValueError as error:
            if str(error).startswith("setup exited 0, expected 1"):
                raise ValueError(f"mainnet endorsement passed: {label}") from None
            raise
        c.insist(b"/setup/endorse refused (network)" in result.stderr, f"wrong mainnet refusal: {label}")
    case = root / "pilot"
    case.mkdir()
    # The backend is a local fixture reporting the network string. No Bitcoin Core or peer is contacted.
    with ceremony(case, node, operator, inventory, ports=l.available_ports(5), backends=["127.0.0.1:8332"] * 5,
                  network="bitcoin", flags=("--pilot-mainnet",), escape_keys=3, escape_form=locked_multisig) as vault:
        refused = run([operator, "test-sign", "--sealed", vault.sealed, "--key", "missing"], cwd=case, expect=1)
        c.insist(b"the built-in test signer never signs for network bitcoin" in refused.stderr,
                 "the built-in test signer took a mainnet vault")
    print("Setup pilot and test override refusals: PASS")


def startup(root, node, operator, verifier, inventory):
    ports = l.available_ports(5)
    with ceremony(root, node, operator, inventory, ports=ports, backends=["127.0.0.1:8332"] * 5) as kit:
        run([verifier, "verify", kit.sealed], cwd=root)
        for guardian in kit.guardians:
            guardian.serving_line()
        result = run([operator, "backup", "verify", kit.sealed], cwd=root, expect=3)
        c.insist(b"configuration.toml is public and matches" in result.stdout, "backup missed configuration")
    print("Installed setup: verifier, serving guardians, withdrawn routes and backup passed")


def submission(folder):
    """The submitting commands of the programs in `folder`, in a namespace of their own. Its tmpfs hides this run's."""
    script = Path(__file__).resolve().with_name("submit.py")
    result = subprocess.run([sys.executable, "-I", script, folder], capture_output=True, text=True, timeout=400)
    c.insist(result.returncode == 0, result.stderr.strip()[-3000:])
    print(result.stdout, end="")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("--only", choices=("start", "refuse", "watch", "reads", "queue", "submit", "escape", "desk"))
    args = parser.parse_args()
    inventory = []
    with c.ram_folder("btc-policy-kit-") as root, l.stopping_guardians():
        installed = root / "bin"
        installed.mkdir()
        for name in ("btc-policy-node", "btc-policy-operator", "btc-policy-verify"):
            shutil.copyfile(args.bin / name, installed / name)
            (installed / name).chmod(0o755)
        node, operator, verifier = (installed / name for name in
                                    ("btc-policy-node", "btc-policy-operator", "btc-policy-verify"))
        for name, check in (("start", lambda folder: startup(folder, node, operator, verifier, inventory)),
                            ("refuse", lambda folder: refusals(folder, node, operator, inventory)),
                            ("watch", lambda folder: watch.check(folder, node, operator, inventory)),
                            ("reads", lambda folder: watch.reads(folder, node, operator, inventory)),
                            ("queue", lambda folder: watch_queue.check(folder, node, operator, inventory)),
                            ("submit", lambda folder: submission(args.bin.resolve())),
                            ("escape", lambda folder: escape_wallet.check(folder, node, operator, inventory)),
                            ("desk", lambda folder: ceremony_desk.check(folder, node, operator, inventory))):
            if args.only in (None, name):
                (root / name).mkdir()
                check(root / name)
    print("kit: PASS")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.SubprocessError, OSError) as error:
        print(f"kit: {error}", file=sys.stderr)
        sys.exit(1)
