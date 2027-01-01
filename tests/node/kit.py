#!/usr/bin/env python3
"""Run the guardian-local ceremony with the built binaries: guardians, assemble, endorse, seal.

Each guardian is one `btc-policy-node --ceremony` process that draws its key and enrolls its PINs
in memory and keeps them there until it serves. The test holds the other secrets a real ceremony
spreads over a user, three cold keys and the coordinator, and the PINs, so that it can check that
none of them reaches a file the coordinator publishes."""

import argparse
import base64
from dataclasses import dataclass, field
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
import watch
import watch_queue

BIN = Path(__file__).resolve().parents[2] / ".lake/build/bin"
PLACEHOLDER = re.compile(r'"REPLACE-ON-THE-GUARDIAN:[^"]*"')
RETIRED = ("node_key_salt", "node_key_ops", "node_key_mem_kib", "pin_slots", "pin_normal_hash", "pin_duress_hash")
POLICY = {name: c.FIXTURES[name] for name in (
    "max_derivation_index", "hot_max_per_tx", "hot_max_per_window", "hot_window_secs", "refresh_min_interval_secs",
    "refresh_max_feerate", "escape_coverage_pct", "escape_feerate_floor", "policy_version", "hold_secs",
    "max_commitment_age_secs", "duress_delay_secs")} | {"max_msg_bytes": c.MAX_MSG_BYTES}


@dataclass
class Kit:
    sealed: Path
    manifest: dict
    folders: list
    configs: list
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


def run(args, stdin=b"", cwd=None, expect=0):
    result = subprocess.run([str(a) for a in args], input=stdin, cwd=cwd, env={}, capture_output=True, timeout=120)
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


def fill(template, secrets_by_key):
    """What a guardian does by hand: write its own secrets over the template's placeholders."""
    def secret(match):
        name = match[1]
        c.insist(name in secrets_by_key, f"no test secret for the placeholder of {name}")
        return f"{name} = {json.dumps(secrets_by_key[name])}"
    text = re.sub(r"^([a-z_]+) = " + PLACEHOLDER.pattern + "$", secret, template, flags=re.M)
    c.insist(not PLACEHOLDER.search(text), "a placeholder survived")
    return text


def ceremony(root, node, operator, inventory, *, ports, backends, hosts=("127.0.0.1",) * 5, network="regtest",
             recovery_lock=c.RECOVERY_LOCK, policy=POLICY, escape_operator=None, flags=("--allow-weak-kdf",),
             secrets_for=lambda index: {}, inside=lambda index, folder, command: command, recovery=None, more=(),
             escape_keys=1, escape_form=None):
    """One vault from five guardian processes in folders of their own and one coordinator folder.
    `inside(k, folder, command)` wraps every command of the guardian spawned k-th: its host and
    its namespaces. That guardian serves at hosts[k], ports[k], beside backends[k], with
    `secrets_for(k)`, whatever node id its key gives it. The first also pins the endpoints in `more`.
    The escape wallet is a P2WPKH one, with `escape_keys` 3 a 2-of-3 multisig, or what `escape_form` makes
    of its keys."""
    testnet = network != "bitcoin"
    pins = (b"1" + c.secret(inventory, 8).hex().encode(), b"9" + c.secret(inventory, 8).hex().encode())
    inventory.extend(pins)
    # The ceremony takes the weak-cost setting, and the endorsement and the start the pilot one.
    weak = tuple(flag for flag in flags if flag != "--pilot-mainnet")
    pilot = tuple(flag for flag in flags if flag == "--pilot-mainnet")
    guardians = []
    for index in range(5):
        folder = root / f"guardian-{index}"
        guardian = l.Guardian(node, folder, pins, flags=weak,
                              wrap=lambda command, index=index, folder=folder: inside(index, folder, command))
        guardian.spawn_index, guardian.pilot = index, pilot
        c.insist((folder / "bundle.json").stat().st_mode & 0o777 == 0o600, "bundle file is not owner-only")
        c.insist(not any(path.name not in ("bundle.json", "ceremony.sock") for path in folder.iterdir()),
                 "the ceremony wrote more than its public bundle and its socket")
        guardians.append(guardian)
    # Node ids follow the signing keys.
    guardians.sort(key=lambda guardian: guardian.signing_pubkey)

    user = c.secret(inventory)
    # The coordinator's request key is made by the kit, in a folder of its own beside the public desk.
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
    spec = {"network": network, "user_pubkey": c.public(user).hex(),
            "recovery_pubkeys": [c.public(s).hex() for s in recovery], "recovery_timelock": recovery_lock,
            "coordinator_auth_pubkey": c.public(coordinator).hex(), "escape_descriptor": descriptor,
            "hot_allowlist": [hot.descriptor], "policy": policy, "read_auth": hosts[0] != "127.0.0.1",
            "guardians": [{"signing_pubkey": g.signing_pubkey, "channel_pubkey": g.channel_pubkey,
                           "endpoints": [f"{hosts[g.spawn_index]}:{ports[g.spawn_index]}", *(() if g.spawn_index else more)],
                           "chain_backend": backends[g.spawn_index]} for g in guardians]}
    if escape_operator is not None:
        spec["escape_operator"] = escape_operator
    (desk / "ceremony.json").write_text(c.dump(spec))
    run([operator, "ceremony", "assemble", "--spec", desk / "ceremony.json", "--out", desk / "assembly"], b"yes\n", desk)
    for index, guardian in enumerate(guardians):
        shutil.copyfile(desk / "assembly" / f"node-{index}.unsigned.toml", guardian.folder / "unsigned.toml")
        endorsed = guardian.call("--endorse", guardian.folder / "unsigned.toml", *pilot)
        (desk / "assembly" / f"endorsement-{index}.txt").write_bytes(endorsed.stdout)
    run([operator, "ceremony", "seal", "--assembly", desk / "assembly"], cwd=desk)

    sealed = desk / "assembly" / "sealed"
    manifest = json.loads((sealed / "manifest.json").read_text())
    c.insist(c.manifest_hash(manifest) == manifest["manifest_hash"] == (sealed / "manifest-hash.txt").read_text().strip(),
             "the sealed manifest hash differs from the independent encoder's")
    for entry in manifest["nodes"]:
        c.verify_endorsement(manifest, entry)
    configs = []
    for index, guardian in enumerate(guardians):
        template = (sealed / f"node-{index}.toml").read_text()
        c.insist(not any(key in template for key in RETIRED), "a sealed template holds a retired secret key")
        text = fill(template, secrets_for(guardian.spawn_index))
        c.insist(not c.names_pin_role(text), "node configuration names a PIN role")
        c.write_private(guardian.folder / "config.toml", text)
        configs.append(guardian.folder / "config.toml")
    c.scan_evidence(desk, inventory)
    return Kit(sealed, manifest, [guardian.folder for guardian in guardians], configs, guardians, pins, user,
               recovery, coordinator, (*escape, hot))


def multisig(expressions):
    return c.checksum(f"wsh(sortedmulti(2,{','.join(expressions)}))")


def locked_multisig(expressions):
    """Any two of the keys, 14 days after the coin confirmed (`DOM-11`)."""
    return c.checksum(f"wsh(and_v(v:multi(2,{','.join(expressions)}),older(2016)))")


def escape_keys(core, wallet, *destinations, held=(0, 1), form=multisig):
    """A Core descriptor wallet that holds the private side of a sealed escape descriptor: of its one key, or
    of the `held` keys of several in this `form`."""
    def private(destination):
        number = 0
        for char in destination.expression.split("]")[1].split("/")[0]:
            number = number * 58 + c.BASE58.index(char)
        chain_code = number.to_bytes(82, "big")[13:45]
        return c.base58check(bytes.fromhex("04358394") + bytes(9) + chain_code + b"\x00" + destination.scalars[0]) + "/*"

    keys = [private(row) if place in held else row.expression for place, row in enumerate(destinations)]
    descriptor = form(keys) if destinations[1:] else c.checksum(f"wpkh({keys[0]})")
    core("createwallet", wallet, False, True)
    done = core("importdescriptors", [{"desc": descriptor, "timestamp": "now",
                                       "range": [0, 8], "active": True}], wallet=wallet)
    c.insist(done[0]["success"], "the escape keys were not imported")


def refusals(root, node, operator, inventory):
    """V9 and the coordinator's public-only rule."""
    ports = l.available_ports(5)
    backends = ["127.0.0.1:8332"] * 5
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode()}
    mainnet = root / "mainnet"
    # A guardian at the weak PIN cost is for tests, so it takes no mainnet template with the setting either.
    for flags, status, reason in (((), 135, "--pilot-mainnet"), (("--pilot-mainnet",), 149, "test override")):
        mainnet.mkdir()
        try:
            ceremony(mainnet, node, operator, inventory, ports=ports, backends=backends, network="bitcoin",
                     flags=("--allow-weak-kdf", *flags), secrets_for=lambda _: auth)
            raise ValueError(f"a mainnet template was endorsed, not refused with {status}")
        except ValueError as error:
            c.insist(f"exited {status}" in str(error) and reason in str(error), f"mainnet endorsement: {error}")
        finally:
            l.stop_guardians()
        shutil.rmtree(mainnet)
    mainnet.mkdir()
    with ceremony(mainnet, node, operator, inventory, ports=ports, backends=backends, network="bitcoin",
                  flags=("--pilot-mainnet",), secrets_for=lambda _: auth) as pilot:
        guardian = pilot.guardians[0]
        refused = guardian.start(pilot.configs[0], expect=135)
        c.insist(refused.stderr == b"network bitcoin needs the explicit pilot setting --pilot-mainnet\n"
                 and not refused.stdout, "mainnet startup refusal text")
        # With the setting the same start passes V9 and goes on to its chain backend, which this
        # one lacks. The refusal leaves the guardian waiting for another start.
        refused = guardian.start(pilot.configs[0], "--pilot-mainnet", expect=120)
        c.insist(refused.stderr.startswith(b"backend check failed"), "mainnet start with the pilot setting")
        c.insist(guardian.process.poll() is None, "a refused start ended the guardian")
        # Each override alone keeps a guardian off mainnet, at both requests.
        for name, flags, env in (("weak", ("--allow-weak-kdf",), {}),
                                 ("durable", (), {"BTC_POLICY_ALLOW_DURABLE_STORAGE": "1"})):
            other = l.Guardian(node, mainnet / name, pilot.pins, flags=flags, env=env)
            for mode, path in (("--endorse", guardian.folder / "unsigned.toml"), ("--start", pilot.configs[0])):
                other.call(mode, path, "--pilot-mainnet", expect=149)

    # V9: the built-in signer has no setting that makes it sign for mainnet.
    c.write_private(mainnet / "user.key", pilot.user.hex() + "\n")
    (mainnet / "none.psbt").write_text("")
    signer = run([operator, "test-sign", "--sealed", pilot.sealed, "--key", mainnet / "user.key", "--psbt",
                  mainnet / "none.psbt"], cwd=mainnet, expect=1)
    c.insist(signer.stderr == b"refused: the built-in test signer never signs for network bitcoin: "
             b"use an external signer\n" and not signer.stdout, "the built-in test signer took a mainnet vault")

    desk = pilot.sealed.parents[1]
    spec = json.loads((desk / "ceremony.json").read_text())
    for name, value in (("preimage", "40" * 8), ("pin_slots", []), ("node_key_salt", "11" * 16)):
        (desk / "leak.json").write_text(c.dump(spec | {name: value}))
        refused = run([operator, "ceremony", "assemble", "--spec", desk / "leak.json", "--out", desk / "leak"],
                      expect=1)
        c.insist(f"unknown member {name}" in refused.stderr.decode() and not (desk / "leak").exists(),
                 "a coordinator spec with a secret member was assembled")
    # A guardian bundle of the earlier key-derivation ceremony is refused by its first retired member.
    for name, value in (("node_key_salt", "11" * 16), ("node_key_ops", 4), ("node_key_mem_kib", 262144)):
        leaked = dict(spec, guardians=[spec["guardians"][0] | {name: value}, *spec["guardians"][1:]])
        (desk / "leak.json").write_text(c.dump(leaked))
        refused = run([operator, "ceremony", "assemble", "--spec", desk / "leak.json", "--out", desk / "leak"],
                      expect=1)
        c.insist(f"guardian has the unknown member {name}" in refused.stderr.decode() and not (desk / "leak").exists(),
                 "a guardian bundle with a retired key-derivation member was assembled")
    print("mainnet refusals and the public-only spec rule: PASS")


def ceremony_echo(root, node, inventory):
    """No PIN line the ceremony reads is echoed, also the Duress PIN typed ahead of its prompt
    while the full-cost slots are still to be hashed, and the terminal gets its echo back."""
    pins = (b"1" + c.secret(inventory, 8).hex().encode(), b"9" + c.secret(inventory, 8).hex().encode())
    inventory.extend(pins)
    folder = root / "guardian"
    folder.mkdir(mode=0o700)
    master, slave = pty.openpty()
    try:
        original = termios.tcgetattr(slave)
        with subprocess.Popen([node, "--ceremony", folder], stdin=slave, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, cwd=root, env={}) as child:
            try:
                until = time.monotonic() + 10
                while termios.tcgetattr(slave)[3] & termios.ECHO and child.poll() is None and time.monotonic() < until:
                    time.sleep(0.005)
                c.insist(not termios.tcgetattr(slave)[3] & termios.ECHO, "the ceremony did not silence the terminal")
                os.write(master, pins[0] + b"\n" + pins[1] + b"\n")
                bundle = b""
                while not bundle.endswith(b"}\n"):
                    c.insist(select.select([child.stdout], [], [], 120)[0], "the ceremony printed no bundle")
                    chunk = os.read(child.stdout.fileno(), 4096)
                    if not chunk:
                        child.wait(timeout=5)
                        raise ValueError(f"the ceremony ended: {child.stderr.read()[:200]}")
                    bundle += chunk
                c.insist(set(json.loads(bundle)) == {"parent_pubkey", "signing_pubkey", "channel_pubkey"}, "ceremony bundle on a terminal")
                c.insist(termios.tcgetattr(slave) == original, "the ceremony left the terminal echo off")
                c.insist(child.poll() is None and (folder / "ceremony.sock").is_socket(),
                         "the guardian did not stay to take its requests")
            finally:
                child.kill()
                child.wait()
        shown = b""
        while select.select([master], [], [], 0.2)[0]:
            chunk = os.read(master, 4096)
            if not chunk:
                break
            shown += chunk
        c.insist(not any(pin in shown for pin in pins), "the ceremony echoed a PIN line typed ahead")
    finally:
        os.close(master)
        os.close(slave)
    print("ceremony on a terminal: no PIN line echoed, the Duress PIN typed ahead included; echo restored")


def startup(root, node, operator, verifier, inventory):
    """The installed node starts on a configuration the kit generated, once."""
    with http.server.ThreadingHTTPServer((l.HOST, 0), l.Fake) as backend:
        ports = l.available_ports(5)
        auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode()}
        kit = ceremony(root, node, operator, inventory, ports=ports,
                       backends=[f"{l.HOST}:{backend.server_port}"] * 5, secrets_for=lambda _: auth)
        run([verifier, "verify", kit.sealed], cwd=root)
        with kit, l.fake(kit, backend):
            for index in (0, 4):
                expected = [f"node_id {index}\n".encode(),
                            f"signing_pubkey {kit.manifest['nodes'][index]['signing_pubkey']}\n".encode()]
                guardian = kit.guardians[index]
                with guardian:
                    guardian.start(kit.configs[index])
                    c.insist([guardian.line(), guardian.line()] == expected, "generated configuration startup identity")
                    c.insist([guardian.line() for _ in range(3)][-1] == b"serving point reached\n", "serving point")
                    l.check_health(l.read_surface(ports[guardian.spawn_index], "/healthz"), False)
                # Its key went with its process: a new guardian is a new key, refused on this file.
                with l.Guardian(node, root / f"again-{index}", kit.pins) as again:
                    again.start(kit.configs[index], expect=123)
    print("generated configurations: verifier PASS, installed node started on 2 of them, restart refused")


def submission(folder):
    """The submitting commands of the programs in `folder`, in a namespace of their own. Its tmpfs hides this run's."""
    script = Path(__file__).resolve().with_name("submit.py")
    result = subprocess.run([sys.executable, "-I", script, folder], capture_output=True, text=True, timeout=400)
    c.insist(result.returncode == 0, result.stderr.strip()[-3000:])
    print(result.stdout, end="")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("--only", choices=("echo", "start", "refuse", "watch", "reads", "queue", "submit", "escape", "desk"))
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
        for name, check in (("echo", lambda folder: ceremony_echo(folder, node, inventory)),
                            ("start", lambda folder: startup(folder, node, operator, verifier, inventory)),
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
