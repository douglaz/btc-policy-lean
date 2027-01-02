#!/usr/bin/env python3
"""The parts of the pilot kit (deploy/pilot) that run without a VM.

The scripts parse, vm.nix parses, the drills and the soak import and find every name they use, the F22 byte count reads a
pcap the way the drill needs, the report renders a record, --rust-members changes the guardian
program of the VMs it names and nothing else, up.sh refuses what it must before it
builds or boots anything, down.sh signals no process its PID files name unless that process runs
the program the file belongs to, the signet configurations carry their caches and LAN peers, the
funding estimate and fees follow the unit, and the signet sync stops at once on a dead bitcoind. Booting the five VMs is the separate smoke run of
deploy/pilot/README.md."""

import ast
import hashlib
import json
from pathlib import Path
import os
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
from types import ModuleType, SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
KIT = ROOT / "deploy/pilot"
sys.path[:0] = [str(KIT)]
import drills  # noqa: E402
import f22_pilot  # noqa: E402
import soak  # noqa: E402

SCRIPTS = ("up.sh", "down.sh", "status.sh", "ssh.sh", "desk.sh")


def insist(condition, reason):
    if not condition:
        raise ValueError(reason)


def names():
    """Every name the kit takes from another module is there: no gate runs the drills that need the VMs."""
    for script in (drills, f22_pilot, soak):
        for node in ast.walk(ast.parse(Path(script.__file__).read_text())):
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
                module = vars(script).get(node.value.id)
                insist(not isinstance(module, ModuleType) or hasattr(module, node.attr),
                       f"{Path(script.__file__).name}:{node.lineno}: no {node.value.id}.{node.attr}")


def frame(source, destination, sport, dport, sequence, payload):
    tcp = struct.pack(">HHIIBBHHH", sport, dport, sequence, 0, 5 << 4, 0x18, 65535, 0, 0) + payload
    ip = struct.pack(">BBHHHBBH4s4s", 0x45, 0, 20 + len(tcp), 0, 0, 64, 6, 0,
                     bytes(map(int, source.split("."))), bytes(map(int, destination.split("."))))
    return b"\x02" * 6 + b"\x04" * 6 + b"\x08\x00" + ip + tcp


def pcap(frames):
    data = struct.pack("<IHHiIII", 0xA1B2C3D4, 2, 4, 0, 0, 65535, 1)
    for item in frames:
        data += struct.pack("<IIII", 0, 0, len(item), len(item)) + item
    return data


def byte_count(folder):
    class Vault:
        vms = [3, 1, 0, 2, 4]
        port = 7001
    path = folder / "capture.pcap"
    path.write_bytes(pcap([
        frame("10.77.0.13", "10.77.0.11", 40000, 7001, 1, b"a" * 100),
        frame("10.77.0.13", "10.77.0.11", 40000, 7001, 1, b"a" * 100),   # a retransmission
        frame("10.77.0.13", "10.77.0.11", 40000, 7001, 51, b"a" * 60),   # overlap, plus 10 new bytes
        frame("10.77.0.11", "10.77.0.13", 7001, 40000, 9, b"b" * 40),
        frame("10.77.0.13", "10.77.0.11", 40000, 7001, 101, b""),         # an acknowledgement
        frame("10.77.0.2", "10.77.0.11", 50000, 7001, 1, b"c" * 70),      # the desk, not a link
        frame("10.77.0.13", "10.77.0.11", 40001, 18444, 1, b"d" * 30),   # Bitcoin Core, not the vault
    ]))
    links = f22_pilot.link_bytes(path, Vault)
    insist(links == {(0, 1): 110, (1, 0): 40}, f"link bytes: {links}")
    insist(f22_pilot.repeated_connections(path, Vault) == {}, "one connection was reported as repeated")
    path.write_bytes(pcap([frame("10.77.0.13", "10.77.0.11", port, 7001, 1, b"a") for port in (40000, 40002)]))
    insist(f22_pilot.repeated_connections(path, Vault) == {(0, 1): 2}, "a repeated connection was not named")
    path.write_bytes(path.read_bytes()[:-1])
    try:
        f22_pilot.link_bytes(path, Vault)
        raise AssertionError("a truncated capture was read")
    except ValueError as error:
        insist("truncated" in str(error), f"pcap refusal: {error}")
    path.write_bytes(pcap([
        frame("10.77.0.2", "10.77.0.11", 50000, 7001, 8, b"4567"),
        frame("10.77.0.2", "10.77.0.11", 50000, 7001, 5, b"123"),
    ]))
    insist(f22_pilot.pin_markers([b"1234567"], (data for _, data in f22_pilot.streams(path))) == {b"1234567"},
           "a marker split across out-of-order TCP segments escaped the scan")
    path.write_bytes(b"not a capture")
    try:
        f22_pilot.link_bytes(path, Vault)
        raise AssertionError("a file that is not a pcap was read")
    except ValueError as error:
        insist("is not a pcap file" in str(error), f"pcap refusal: {error}")


def timing():
    for pairs, flagged, word in ((4, False, "timing NOT TESTED"), (f22_pilot.TIMED_PAIRS, True, "timing tested")):
        # Each Duress answer takes twice as long as the Normal one beside it.
        normal = [700.0 + n for n in range(pairs)]
        stats = f22_pilot.audit_stats.compare(normal, [2 * value for value in normal], 22)
        low = [stats[name] < f22_pilot.audit_stats.ALPHA for name in ("mann_whitney_p", "ks_p", "permutation_p")]
        insist(any(low) == flagged and f22_pilot.timing(pairs, stats).startswith(word), f"{pairs} pairs: {stats}")


def report(folder):
    record = {"network": "regtest", "steps": [
        {"drill": 1, "step": 1, "name": "hot-spend", "outcome": "ok", "detail": "mined", "at": 1800000000},
        {"drill": 8, "step": 2, "name": "unrequested-pending", "outcome": "attention-reported", "detail": "frozen",
         "at": 1800000060}]}
    drills.report(record, folder / "report.md")
    text = (folder / "report.md").read_text()
    insist("| 1 | hot-spend | ok | mined |\n| 8 | unrequested-pending | attention-reported | frozen |\n" in text
           and "2027-01-15T08:00:00Z to 2027-01-15T08:01:00Z" in text, f"report: {text}")
    template = (ROOT / "docs/pilot-signet-report.md").read_text()
    insist("| Drill | Step | Outcome | Detail |" in template and "| Drill | Step | Outcome | Detail |" in text,
           "the report's table is not the template's")


def mixed_members(folder):
    """--rust-members changes the guardian program of the VMs it names, and only then does a record
    name the programs."""
    insist(drills.rust_members("4, 0") == (0, 4), "--rust-members parsing")
    for text in ("5", "-1", "0,0", "one", "", "0,", ",1", "0,,1"):
        try:
            drills.rust_members(text)
            raise AssertionError(f"--rust-members {text} was accepted")
        except ValueError:
            pass
    state = folder / "mixed"
    (state / "bin").mkdir(parents=True)
    for name in ("btc-policy-node", "btc-policy-operator", "btc-policy-verify"):
        (state / "bin" / name).write_text(name)
    lean = drills.Pilot(state, "regtest", [], False, desk=state / "desk")
    insist({lean.node(vm) for vm in range(5)} == {"/pilot/bin/btc-policy-node"} and lean.mixed() == {},
           "a pilot without --rust-members is not pure Lean")
    try:
        drills.need_rust(state, (0, 1))
        raise AssertionError("--rust-members ran without the Rust guardian")
    except ValueError as error:
        insist("--rust-bin" in str(error), f"missing Rust guardian: {error}")
    binary = state / "bin/btc-policy-node-rs"
    binary.write_text("btc-policy-node-rs")
    binary.chmod(0o700)
    drills.need_rust(state, (0, 1))
    mixed = drills.Pilot(state, "regtest", [], False, desk=state / "desk", rust=(0, 1))
    commands = []
    mixed.ssh = lambda vm, command, **_: commands.append((vm, command))
    insist(mixed.node(1).endswith("/btc-policy-node-rs --v2") and mixed.node(2).endswith("/btc-policy-node"),
           "mixed setup selected the wrong guardian programs")
    # Two draws put the Rust guardians on nodes 0 and 1, the third on nodes 3 and 4.
    keys = iter([*range(5), *range(5), *(4, 3, 2, 1, 0)])
    killed = []

    class Drawn(drills.Vault):
        def guardian(self, _vault, vm):
            return SimpleNamespace(vm=vm, code=str(next(keys)), kill=lambda: killed.append(vm))

    class Paired:
        def __init__(self, code, _):
            self.code = code

        def pair(self):
            return {"signing_pubkey": self.code}

    vault = Drawn.__new__(Drawn)
    vault.pilot, vault.remote = mixed, "/guardian/a"
    programs = ["btc-policy-node"] * 3 + ["btc-policy-node-rs"] * 2
    with patch.object(drills.setup, "Client", Paired):
        for _ in range(3):
            vault.draw(None, programs)
            if vault.programs == programs:
                break
            for member in vault.members:
                member.kill()
    insist(vault.vms == [4, 3, 2, 1, 0] and killed == [*range(5)] * 2,
           f"the redraw for a node order: {vault.vms}, {killed}")
    mixed.step("hot-spend", "mined")
    for pilot, name in ((mixed, "mixed"), (lean, "lean")):
        pilot.record = mixed.record
        drills.write_record(pilot, folder / f"{name}.json")
        record = json.loads((folder / f"{name}.json").read_text())
        drills.report(record, folder / f"{name}.md")
        text = (folder / f"{name}.md").read_text()
        if pilot is lean:
            insist(set(record) == {"drill", "network", "steps"} and "Guardian program" not in text,
                   "a pure-Lean record or report changed")
            continue
        digest = hashlib.sha256(b"btc-policy-node-rs").hexdigest()
        insist(record["binaries"]["btc-policy-node-rs"] == digest and len(record["binaries"]) == 4
               and [vm for vm, program in record["members"].items() if program.endswith("-rs")]
               == ["guardian-0", "guardian-1"], f"mixed record: {record}")
        insist("| guardian-1 | btc-policy-node-rs |\n| guardian-2 | btc-policy-node |\n" in text
               and f"| btc-policy-node-rs | `{digest}` |\n" in text, f"mixed report: {text}")
    all_rust = drills.Pilot(state, "regtest", [], False, desk=state / "desk", rust=range(5))
    insist(drills.NODE not in all_rust.mixed()["binaries"], "an all-Rust federation lists a Lean guardian")


def mixed_status():
    """A mixed vault is well when only its Rust guardians lack a descriptor wallet, and in no other case."""
    row = ("guardian {} 10.77.0.1:7001: serving, not locked down, heartbeat 5 s ago, {}, "
           "vault coins at the tip, history: less than 50 percent used, pending 0")
    wallet, scan = "descriptor wallet serving", "VAULT SCAN FALLBACK"

    def text(*sources, last="status: ATTENTION"):
        return "\n".join([*(row.format(index, source) for index, source in enumerate(sources)), last])

    mixed = text(scan, wallet, wallet, scan, wallet)
    insist(drills.all_well(0, text(*[wallet] * 5, last="status: ok")), "a clean status was refused")
    insist(drills.all_well(3, mixed, (0, 3)) and
           drills.all_well(3, mixed.replace("less than 50 percent used", "50 percent or more used"), (0, 3)),
           "the Rust guardians' scan fallback was refused")
    for bad, rust in ((mixed, (0,)), (mixed, ()), (mixed.replace("5 s ago", "older than 60 s STALE", 1), (0, 3)),
                      (mixed.replace("coins at the tip", "coins behind", 1), (0, 3)),
                      (mixed.replace("less than 50 percent used", "80 percent or more used", 1), (0, 3)),
                      (mixed.replace("less than 50 percent used", "not reported", 1), (0, 3)),
                      (mixed.replace("pending 0", "pending 0, ALERTS [x]", 1), (0, 3)),
                      (mixed.replace("status:", "PENDING NOT SUBMITTED HERE: [x]\nstatus:"), (0, 3)),
                      ("\n".join(mixed.splitlines()[1:]), (0, 3))):
        insist(not drills.all_well(3, bad, rust), f"an unhealthy status passed: {bad}")


def run(args, expect, phrase, **named):
    result = subprocess.run([str(a) for a in args], capture_output=True, text=True, timeout=60, **named)
    insist(result.returncode == expect and phrase in result.stdout + result.stderr,
           f"{args[0].name} {args[1:]}: exit {result.returncode}, {result.stdout[-300:]} {result.stderr[-300:]}")
    return result


def up_refusals(folder):
    up = KIT / "up.sh"
    run((up, "--memory", 4096), 2, "at most 2048 MiB")
    run((up, "--cores", 3), 2, "--cores must be 1 or 2")
    for disk in (2048, 65537, "032768", "4g"):
        run((up, "--disk", disk), 2, "--disk")
    run((up, "--rust-bin"), 2, "requires a directory")
    run((up, "--rust-bin", ""), 2, "requires a directory")
    run((up, "--rust-bin", folder), 2, "has no executable btc-policy-node-rs")
    (folder / "btc-policy-node-rs").mkdir()
    run((up, "--rust-bin", folder), 2, "has no executable btc-policy-node-rs")
    release = folder / "-release build"
    release.mkdir()
    guardian = release / "btc-policy-node-rs"
    guardian.touch()
    guardian.chmod(0o700)
    run((up, "--rust-bin", release.name, "--state-dir", folder / "ambiguous path"), 2,
        "--state-dir", cwd=folder)
    (release / "btc-policy-operator-rs").mkdir()
    run((up, "--rust-bin", release.name), 2, "must be an executable file", cwd=folder)
    run((up, "--state-dir", folder / "ambiguous path"), 2, "--state-dir")
    refused = ROOT / ".lake" / "pilot-in-checkout-with-a-long-name"
    run((up, "--state-dir", refused), 1, "inside a git checkout")
    insist(not refused.exists(), "up.sh created a state directory in the checkout before refusing it")
    # The frozen gate puts TMPDIR under its clone's .git directory.
    with tempfile.TemporaryDirectory(prefix="pilot-busy-", dir="/tmp") as outside:
        (Path(outside) / "up.lock").write_text("")
        run((up, "--state-dir", outside), 1, "up.lock exists")
    if os.access("/dev/kvm", os.R_OK | os.W_OK):
        with socket.socket() as listener:
            listener.bind(("127.0.0.1", 0))
            listener.listen()
            port = listener.getsockname()[1]
            env = os.environ | {"PILOT_SSH_BASE": str(min(port, 65531))}
            with tempfile.TemporaryDirectory(prefix="pilot-port-", dir="/tmp") as outside:
                run((up, "--state-dir", outside), 1, "is taken", env=env)


def alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False


def down_spares_strangers(folder):
    """PID files that name a live process running something else: down.sh leaves it alone."""
    state = folder / "state"
    for path in ("run", "guardian-0", "guardian-1", "guardian-2", "desk/pids", "tools/bin"):
        (state / path).mkdir(parents=True)
    stranger = subprocess.Popen(["sleep", "60"])
    same_program = own_process = None
    try:
        for path in ("run/lan.pid", "run/desk.pid", "guardian-0/qemu.pid", "desk/pids/bitcoind.desk.pid"):
            (state / path).write_text(f"{stranger.pid}\n")
        (state / "up.lock").write_text("")
        (state / "pilot.env").write_text("")
        # A process that runs the program of its PID file is stopped, under its Nix wrapper name too.
        own = state / "tools" / ".qemu-system-x86_64-wrapped"
        (folder / "sleeper.c").write_text("#include <unistd.h>\nint main(void) { sleep(60); return 0; }\n")
        subprocess.run(["cc", "-o", own, folder / "sleeper.c"], check=True)
        same_program = subprocess.Popen([own])
        stale = state / "guardian-2/qemu.pid"
        stale.write_text(f"{same_program.pid}\n")
        stale.with_suffix(".pid.start").write_text("stale\n")
        own_process = subprocess.Popen([own])
        qemu = own_process.pid
        insist(alive(qemu), "the stand-in QEMU did not start")
        file = state / "guardian-1/qemu.pid"
        file.write_text(f"{qemu}\n")
        boot = Path("/proc/sys/kernel/random/boot_id").read_text().strip()
        start = Path(f"/proc/{qemu}/stat").read_text().rsplit(") ", 1)[1].split()[19]
        file.with_suffix(".pid.start").write_text(f"{boot}:{start}\n")
        run((KIT / "down.sh", "--state-dir", state), 0, "pilot stopped")
        insist(stranger.poll() is None, "down.sh signalled a process that is not the pilot's")
        insist(same_program.poll() is None, "down.sh signalled a reused PID running the expected program")
        insist(own_process.wait(timeout=2) < 0 and not file.exists(), "down.sh did not stop the pilot's own process")
        insist(not (state / "up.lock").exists() and not (state / "run").exists()
               and not (state / "guardian-0/qemu.pid").exists(), "down.sh left its locks")
        run((KIT / "down.sh", "--state-dir", state, "--purge"), 0, "removed")
        insist(not state.exists(), "down.sh --purge left the state folder")
    finally:
        stranger.kill()
        stranger.wait()
        if same_program is not None:
            same_program.kill()
            same_program.wait()
        if own_process is not None:
            own_process.kill()
            own_process.wait()


def rollback_after_error():
    class Pilot:
        calls = []

        def ssh(self, vm, command):
            self.calls.append(vm)
            if vm == 2:
                raise ValueError("reset failed")
    for reset in (drills.netem, drills.partition):
        pilot = Pilot()
        pilot.calls = []
        try:
            reset(pilot, range(5), None)
            raise AssertionError("a rollback failure was ignored")
        except ValueError as error:
            insist(str(error) == "reset failed" and sorted(pilot.calls) == list(range(5)),
                   "a rollback failure prevented other VMs from being cleaned")


def signet_desk(folder):
    state = folder / "signet-pilot"
    (state / "desk").mkdir(parents=True)
    with patch.object(drills.subprocess, "Popen"), patch.object(drills, "until"), \
            patch.object(drills.Pilot, "pid_file"):
        first = drills.Pilot(state, "signet", [], False)
        desk = drills.DeskCore(first)
        desk.mesh([])
        desk.start()
        config = (first.keys / "bitcoin.conf").read_text()
        insist(not (desk.path / "bitcoin.conf").exists(), "the data directory holds the new RPC credentials")
        insist("signet=1\n" in config and "minrelaytxfee=0.00002\n" in config and "[regtest]" not in config,
               "the desk's signet configuration differs from its pilot chain")
        second_run = first.desk.with_name("run-next")
        (second_run / "keys").mkdir(parents=True)
        second = drills.DeskCore(SimpleNamespace(state=state, network="signet", desk=second_run,
                                                 inventory=[], keys=second_run / "keys"))
        insist(second.path == desk.path, "the next signet run discarded the funded wallet and chain")
        insist("shrinkdebugfile=1\n" in config and
               all(f"addnode=10.77.0.1{vm}:38333\n" in config for vm in range(5)), "the desk does not dial the guardians")
        guardian = drills.VmCore(first, 3)
        guardian.mesh([desk, *(drills.VmCore(first, vm) for vm in range(3))])
        config = guardian.conf()
        insist(all(line in config for line in ("txindex=1\n", "dbcache=256\n", "maxconnections=16\n",
                                                "shrinkdebugfile=1\n", "whitelist=download,in,out@10.77.0.0/24\n",
                                                "addnode=10.77.0.10:38333\n", "addnode=10.77.0.12:38333\n"))
               and "dnsseed=0" not in config and "addnode=10.77.0.2:" not in config,
               f"a guardian's signet configuration: {config}")


def amounts(folder):
    """The unit scales what the drills move; the Recovery fee stays at its regtest value until
    the unit is too small for it."""
    insist(drills.funding(drills.ALL, 100_000) == (1_950_000, 1_990_000), "the signet funding of all eleven drills")
    insist(drills.funding((7,), 100_000) == drills.funding((1, 7), 100_000) == (150_000, 154_000),
           "drill 7 funds drill 1's vault once")
    def pilot(network, unit=None):
        state = Path(tempfile.mkdtemp(dir=folder))
        return drills.Pilot(state, network, [], False, unit)
    fees = {unit: pilot("signet", unit).recovery_fee for unit in (drills.COIN, 100_000)}
    insist(fees == {drills.COIN: 10000, 100_000: 5000}, f"fees: {fees}")
    insist(pilot("regtest").unit == drills.COIN and pilot("signet").unit == 100_000, "the default units")
    try:
        pilot("signet", 50_000)
        raise AssertionError("a unit too small for the fees was accepted")
    except ValueError as error:
        insist("--unit-sats" in str(error), f"unit refusal: {error}")


def coins_go_back_past_a_failure():
    """One vault whose coins cannot move is named, and the coins of the others still go back."""
    chain = SimpleNamespace(mine=lambda: None, advance=lambda seconds: None, unconfirmed=set())
    pilot = SimpleNamespace(vaults=[SimpleNamespace(name=name, cold=()) for name in "ab"] + [SimpleNamespace(name="unsealed")])

    def recover(_pilot, _chain, vault):
        if vault.name == "a":
            raise ValueError("no quorum of keys")
        return "22" * 32

    with patch.object(drills, "sweep", lambda *_: "11" * 32), patch.object(drills, "recover", recover):
        detail, whole = drills.give_back(pilot, chain)
    insist(not whole and "vault a: no quorum of keys" in detail and f"vault b {'22' * 32}" in detail
           and "unsealed" not in detail and chain.unconfirmed == {"11" * 32, "22" * 32}, f"coins returned: {detail}")


def sync_stops_on_a_dead_daemon():
    class Dead:
        up = True
        vm = 1

        def probe(self):
            raise ValueError("bitcoind on guardian-1 is not running; its debug.log ends:\nDisk space is too low!")
    chain = SimpleNamespace(live=lambda: [Dead()], progress=drills.Chain.progress)
    started = time.monotonic()
    try:
        drills.Chain.sync(chain)
        raise AssertionError("the sync waited on a dead bitcoind")
    except ValueError as error:
        insist("Disk space is too low!" in str(error) and time.monotonic() - started < 5, f"sync: {error}")


def soak_safety(folder):
    state = folder / "soak-pilot"
    state.mkdir()
    survivor = soak.Soak(state)
    survivor.folder.mkdir()
    insist(drills.soaking(state), "drills can reset a soak before init writes its record")
    survivor.log.write_text('{"kind":"check"}\n{"kind":')
    survivor.append({"kind": "stop"})
    insist(survivor.rows() == [{"kind": "check"}, {"kind": "stop"}], "a torn checkpoint poisons the log")
    insist(str(survivor.secrets).startswith("/dev/shm/"), "soak operator secrets live in the disk-backed state")
    with drills.pilot_lock(state):
        try:
            with drills.pilot_lock(state):
                raise AssertionError("two commands got the pilot lock")
        except ValueError as error:
            insist("another pilot command" in str(error), f"lock refusal: {error}")


def stop_after_partial_soak_init(folder):
    state = folder / "partial-soak"
    state.mkdir()
    survivor = soak.Soak(state)
    survivor.folder.mkdir()
    survivor.facts = {"name": "survivor", "stopped": None}
    survivor.save()

    def open_incomplete(instance, attach):
        instance.chain = SimpleNamespace(vms=[])
        raise KeyError("desk_rpc")

    with patch.object(soak.Soak, "open", open_incomplete), patch.object(soak.Soak, "cleanup") as cleanup, \
            patch.object(soak, "report"):
        # Its memory folder is gone too, as on a second `stop` after one that was interrupted, or after a restart.
        insist(soak.stop(SimpleNamespace(state_dir=state)) == 1, "stop took a partial initialization for a scanned one")
        cleanup.assert_called_once_with(attached=True)
    insist(survivor.rows()[0]["outcome"] == "NOT SCANNED" and json.loads(survivor.record.read_text())["stopped"],
           "the partial teardown was not recorded")


def soak_secret_scan(folder):
    """`stop` on a soak it attaches to as init left it: a secret in the soak's folder fails it, one where the
    drills' scan does not look does not, and without the vault's secrets on record nothing counts as scanned."""
    secret = b"0123456789abcdef"

    def stopped(name, *, inventory=None, leak=None, facts=()):
        state = folder / name
        (state / "desk").mkdir(parents=True)
        survivor = soak.Soak(state)
        sealed = survivor.folder / "survivor/setup/sealed"
        sealed.mkdir(parents=True)
        (survivor.folder / "core-desk").mkdir()
        (survivor.folder / "core-desk/bitcoin.conf").write_bytes(secret)
        (sealed / "manifest.json").write_text('{"vault_descriptor": "raw(00)"}')
        if leak:
            (survivor.folder / "leak").write_bytes(leak)
        survivor.facts = {"name": "survivor", "stopped": None, "network": "regtest", "unit": drills.COIN, "port": 7100,
                          "desk_rpc": 1, "policy": {}, "vms": [*range(5)], "created": 0, "spends": 0, "refreshes": 0}
        for fact in facts:
            del survivor.facts[fact]
        survivor.save()
        survivor.ram.mkdir(mode=0o700)
        try:
            survivor.secrets.write_text(json.dumps({"cores": ["00"] * 6, "pins": ["1", "9"]} | (
                {} if inventory is None else {"inventory": [value.hex() for value in inventory]})))
            with patch.object(soak.Soak, "cleanup"):
                code = soak.stop(SimpleNamespace(state_dir=state))
            insist(not survivor.ram.exists(), f"{name}: stop kept the soak's secrets")
        finally:
            shutil.rmtree(survivor.ram, ignore_errors=True)
        row = survivor.rows()[-1]
        return code, row["outcome"], row["detail"]

    code, outcome, detail = stopped("scanned", inventory=[secret])
    insist((code, outcome) == (0, "ok") and "hold none of its 1 scalars" in detail, f"a clean soak: {outcome}: {detail}")
    code, outcome, detail = stopped("leaking", inventory=[secret], leak=secret.hex().encode())
    insist((code, outcome) == (1, "FAILED") and "secret scan: " in detail, f"a leaking soak: {outcome}: {detail}")
    # A soak of the kit before the record, and one that cannot be attached to although its secrets are on record.
    code, outcome, detail = stopped("unrecorded", leak=secret)
    insist((code, outcome) == (1, "NOT SCANNED") and "no secret scan" in detail, f"an unrecorded soak: {outcome}: {detail}")
    code, outcome, detail = stopped("unattached", inventory=[secret], leak=secret, facts=["policy"])
    insist((code, outcome) == (1, "FAILED") and "secret scan: " in detail, f"an unattached soak: {outcome}: {detail}")


def main():
    for name in SCRIPTS:
        subprocess.run(["bash", "-n", KIT / name], check=True)
    subprocess.run(["nix-instantiate", "--parse", KIT / "vm.nix"], check=True, stdout=subprocess.DEVNULL)
    with tempfile.TemporaryDirectory(prefix="pilot-kit-") as directory:
        folder = Path(directory)
        names()
        byte_count(folder)
        timing()
        report(folder)
        mixed_members(folder)
        mixed_status()
        up_refusals(folder)
        down_spares_strangers(folder)
        rollback_after_error()
        signet_desk(folder)
        amounts(folder)
        sync_stops_on_a_dead_daemon()
        coins_go_back_past_a_failure()
        soak_safety(folder)
        stop_after_partial_soak_init(folder)
        soak_secret_scan(folder)
    print("pilot kit: scripts and vm.nix parse, names, byte count, report, mixed members, up.sh refusals, down.sh spares strangers, "
          "signet configurations, amounts, sync fail-fast: PASS")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"pilot kit: {error}", file=sys.stderr)
        sys.exit(1)
