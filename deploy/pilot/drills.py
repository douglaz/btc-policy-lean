"""The pilot drills: five guardian VMs, the desk, the installed binaries and nothing else.

Runs inside the desk namespace of a pilot that deploy/pilot/up.sh booted:

    deploy/pilot/desk.sh --state-dir DIR python3 -I deploy/pilot/drills.py --state-dir DIR \\
        [--network regtest|signet] [--drills 1,2,...|smoke] [--unit-sats N] [--sync-only] \\
        [--rust-members 0,1] [--record FILE] [--report FILE]

The desk is the coordinator's place on lan0 (10.77.0.2): its Bitcoin Core, the coordinator
key, the journal, `watch` with its hook, and the escape wallet. Every guardian step runs on
its own VM over SSH. One process draws its key, pairs, endorses, prepares its PIN slots and serves
on the same listener. Its key and PIN slots stay in that process. The harness plays the people:
it types the PINs, carries pairing codes over pipes, kills
processes, shapes and cuts links, steps clocks and reboots VMs.

Each drill seals its own vault, because most of them end in Lockdown or in guardian deaths.
Drill 9 reboots a VM, which ends every guardian on it, so it runs last. On regtest the desk
mines and steps time; on signet the drills wait for blocks and for the Recovery lock, and the
desk wallet `pilot` must hold valueless signet coins before the run.

Every amount a drill moves is a share of --unit-sats: a vault is funded with one or two units
and a Hot spend moves a tenth or three tenths of one. The unit is 100,000,000 sats on regtest
and 100,000 on signet, where all eleven drills need 0.0199 sBTC. --sync-only starts and
syncs the six Bitcoin Core instances, opens the desk wallet and prints its funding address and
what the selected drills need, then stops.

--rust-members names the VMs, 0 to 4, whose guardians run `btc-policy-node-rs --v2` in place of
btc-policy-node, from the binary up.sh --rust-bin installed. Everything else stays the same: the
flags, the ceremony and the desk's programs. The record and the report then name each VM's guardian
program and the SHA-256 of every program the run used.

  1  Hot spend and Refresh; a Hot whose accepting guardian dies in Hold is released by the
     four survivors
  2  Duress PIN: the Normal answer, Lockdown on every guardian, the standalone Escape
  3  a below-floor Escape paid for by `escape-wallet serve` over TLS 1.3 in its export window
  4  netem delay and loss on one link, then on all five: no early release, no missed Lockdown
  5  two guardians cut off by nftables during Duress while a Hot is in Hold: no Hot broadcast
  6  one guardian's Bitcoin Core down across T: it latches, the others complete the Escape
  7  one, two and three guardians dead: `watch` alerts each, spends succeed at one and two
     lost, cold Recovery after the 2,048 s lock rescues the coins
  8  a pending spend the journal does not hold: `watch` alerts in Hold, `freeze` stops it
  9  a guardian VM rebooted: the key goes with the old process, and a replacement refuses to
     endorse the original configuration
  10 one guardian's clock stepped: freshness rejects, a `watch` burst alert, no early release,
     Lockdown lands
  11 F22 across VMs: paired Normal and Duress timing and bytes, and no PIN on the wire
     (deploy/pilot/f22_pilot.py)
"""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
import fcntl
from contextlib import ExitStack, contextmanager
from decimal import Decimal
import hashlib
import http.client
import json
import math
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.dont_write_bytecode = True
sys.path[:0] = [str(REPO / "deploy/pilot"), str(REPO / "tests/regtest"), str(REPO / "tests"), str(REPO / "tests/node")]
import ceremony as c  # noqa: E402
import setup_wire as setup  # noqa: E402
import journey as j  # noqa: E402
import kit as k  # noqa: E402
import lifecycle as l  # noqa: E402
from ceremony import insist  # noqa: E402
from journey import COIN, log, until  # noqa: E402

LAN = "10.77.0."
DESK = LAN + "2"
GUEST_BIN = "/pilot/bin/"
NODE, RUST_NODE = "btc-policy-node", "btc-policy-node-rs"
# 0x00400000 | 4: four 512-second units, a 2,048 s relative lock for the sacrificial vaults.
LOCK = 0x00400000 | 4
TIMING = {
    "regtest": {"hold_secs": 30, "combine_slack_secs": 60, "duress_delay_secs": 20, "epsilon_secs": 0,
                "delivery_horizon_secs": 10},
    "signet": {"hold_secs": 300, "combine_slack_secs": 180, "duress_delay_secs": 60, "epsilon_secs": 60,
               "delivery_horizon_secs": 60},
}
PORTS = {"regtest": (18443, 18444), "signet": (38332, 38333)}
ALL = tuple(range(1, 12))
SMOKE = (1, 4, 5, 8, 9)
UNIT = {"regtest": COIN, "signet": 100_000}
# The smallest unit: its Recovery fee, a twentieth of it, still pays 2 sat/vB, and an Escape that
# pays several times that still delivers 95 % of what drill 1 leaves.
MIN_UNIT = 100_000
# The most each drill puts into its vaults, in half units. Drill 3 takes a small part of its share. Drill 7 runs inside drill 1, and drill 11
# funds one unit per trial, two trials per F22 pair.
FUNDING = {1: (2, 1), 2: (2,), 3: (2,), 4: (2, 2), 5: (2, 2), 6: (2,), 7: (2, 1), 8: (2,), 9: (), 10: (2, 2)}
# What the desk wallet pays per funding transaction on signet, at FUND_RATE sat/vB, with room
# for a few inputs.
FUND_RATE = 5
FUND_RESERVE = 2_000
# Public signet: a backend that gains no block for STALL seconds, or a sync past SYNC seconds,
# fails the run, and progress is logged every PROGRESS seconds.
SYNC, STALL, PROGRESS = 24 * 3600, 1800, 60
# Starting a kept signet chain reads its block index before RPC answers.
WARMUP = {"regtest": 120, "signet": 1800}


def funding(drills, unit, pairs=4, reserve=FUND_RESERVE):
    """(sats the vaults of `drills` take, sats with the desk wallet's fees) at `unit`."""
    halves = [half for number in sorted(set(drills) - ({7} if 1 in drills else set()))
              for half in (FUNDING[number] if number != 11 else (2,) * (2 * pairs))]
    vaults = sum(halves) * unit // 2
    return vaults, vaults + reserve * len(halves)


def sbtc(sats):
    return f"{Decimal(sats) / COIN:.8f}"


def address(vm):
    return f"{LAN}1{vm}"


def rust_members(text):
    """The VM indices of --rust-members, in order."""
    parts = [part.strip() for part in text.split(",")]
    if any(part not in {"0", "1", "2", "3", "4"} for part in parts) or len(set(parts)) != len(parts):
        raise ValueError(text)
    return tuple(sorted(map(int, parts)))


HEALTHY_ROW = re.compile(
    r"guardian (\d) \S+: serving, not locked down, heartbeat \d+ s ago, "
    r"(descriptor wallet serving|VAULT SCAN FALLBACK), vault coins at the tip, "
    r"history: (?:less than 50 percent used|50 percent or more used), pending \d+")


def all_well(code, text, rust_nodes=()):
    """`status` says ok, or its only complaint is that Rust guardians, which keep no descriptor
    wallet, follow the vault by scan and blocks."""
    lines = text.splitlines()
    if code == 0:
        return lines[-1:] == ["status: ok"]
    rows = [HEALTHY_ROW.fullmatch(line) for line in lines if line.startswith("guardian ")]
    return (code == 3 and lines[-1:] == ["status: ATTENTION"] and all(rows) and
            [int(row[1]) for row in rows] == list(range(5)) and
            {int(row[1]) for row in rows if row[2] == "VAULT SCAN FALLBACK"} <= set(rust_nodes) and
            "PENDING NOT SUBMITTED HERE" not in text)


def need_rust(state, members):
    binary = state / "bin" / RUST_NODE
    insist(not members or (binary.is_file() and os.access(binary, os.X_OK)),
           f"--rust-members needs {RUST_NODE} in {state / 'bin'}: run up.sh with --rust-bin")


@contextmanager
def pilot_lock(state):
    """Serialize commands that share the pilot's processes and state."""
    fd = os.open(state, os.O_RDONLY | os.O_DIRECTORY)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("another pilot command is running") from None
        yield
    finally:
        os.close(fd)


# The guest shell records the kernel's start time and boot ID before returning to the desk.
# Only a matching live process is eligible for a signal.
REMOTE_IDENTITY = r"""
token() {
    case $1 in ''|0*|*[!0-9]*) return 1 ;; esac
    stat=$(cat "/proc/$1/stat" 2>/dev/null) || return 1
    set -- ${stat##*) }
    [ "$1" != Z ] || return 1
    printf '%s:%s\n' "$(cat /proc/sys/kernel/random/boot_id)" "${20}"
}
matches() {
    pid=$(cat "$file" 2>/dev/null) &&
        actual=$(token "$pid") &&
        [ "$actual" = "$(cat "$file.start" 2>/dev/null)" ]
}
"""


def remote_process(file, action):
    return f"file={file};\n{REMOTE_IDENTITY}\n{action}"


# What a scan for secrets leaves out of the desk folder: the holders' keys and the desk's Bitcoin Core.
SCAN_EXCLUDED = ("keys", "core-desk")


def host_load():
    """The host's load averages over 1, 5 and 15 minutes: a loaded host stretches every time a drill measures."""
    return [round(value, 1) for value in os.getloadavg()]


class Pilot:
    """The running pilot as the desk sees it."""

    def __init__(self, state, network, inventory, weak, unit=None, desk=None, keys=None, rust=()):
        self.state, self.network, self.inventory = state, network, inventory
        self.tools = state / "tools/bin"
        self.bin = state / "bin"
        self.rust = tuple(rust)
        # One folder per run, unless the caller keeps one (the soak). Everything in it but `keys`
        # and the desk's Bitcoin Core is public.
        (state / "desk").mkdir(mode=0o700, exist_ok=True)
        self.pids = state / "desk" / "pids"
        self.pids.mkdir(exist_ok=True)
        self.desk = desk or state / "desk" / time.strftime("run-%Y%m%dT%H%M%SZ", time.gmtime())
        self.desk.mkdir(mode=0o700, exist_ok=desk is not None)
        self.keys = keys or self.desk / "keys"
        self.keys.mkdir(mode=0o700, exist_ok=desk is not None)
        # A soak's daemons outlive the command that started them.
        self.detach = desk is not None
        self.unit = UNIT[network] if unit is None else unit
        insist(self.unit >= MIN_UNIT and self.unit <= COIN, f"--unit-sats is {MIN_UNIT} to {COIN}")
        # A fee pays for vbytes, so it keeps its regtest value until the unit is too small for it.
        self.recovery_fee = min(10000, self.unit // 20)
        self.flags = ("--allow-weak-kdf",) if weak else ()
        self.env = {"PATH": f"{self.tools}:{os.environ.get('PATH', '')}", "HOME": str(state / "ssh")}
        self.operator, self.verifier = self.bin / "btc-policy-operator", self.bin / "btc-policy-verify"
        self.record = []
        self.drill = 0
        self.vaults = []
        self.opened = int(time.time())

    def program(self, vm):
        """The guardian program VM `vm` runs."""
        return RUST_NODE if vm in self.rust else NODE

    def node(self, vm):
        """The start of every guardian command on VM `vm`."""
        return GUEST_BIN + self.program(vm) + (" --v2" if vm in self.rust else "")

    def mixed(self):
        """What a record of a mixed federation adds: each VM's guardian program, and the SHA-256
        of the programs the run uses. Empty when every guardian is pure Lean."""
        if not self.rust:
            return {}
        members = {f"guardian-{vm}": self.program(vm) for vm in range(5)}
        used = (*sorted(set(members.values())), self.operator.name, self.verifier.name)
        return {"members": members,
                "binaries": {name: hashlib.sha256((self.bin / name).read_bytes()).hexdigest() for name in used}}

    def step(self, name, detail, outcome="ok"):
        self.record.append({"drill": self.drill, "step": len(self.record) + 1, "name": name, "outcome": outcome,
                            "detail": detail, "at": int(time.time()), "load": host_load()})
        log(f"drill {self.drill} {name}: {detail}")

    def ssh_args(self, vm, command):
        return [str(self.tools / "ssh"), "-F", "/dev/null", "-i", str(self.state / "ssh/id_ed25519"),
                "-o", "IdentitiesOnly=yes", "-o", "StrictHostKeyChecking=accept-new",
                "-o", f"UserKnownHostsFile={self.state}/ssh/known_hosts-yes", "-o", "ConnectTimeout=10",
                "-o", "BatchMode=yes", "-o", "LogLevel=ERROR", f"root@{address(vm)}", command]

    def ssh(self, vm, command, stdin=b"", expect=0, timeout=180):
        result = subprocess.run(self.ssh_args(vm, command), input=stdin, env=self.env, capture_output=True,
                                timeout=timeout)
        insist(expect is None or result.returncode == expect,
               f"guardian-{vm}: {command[:90]!r} exited {result.returncode}, not {expect}: "
               f"{result.stderr.decode(errors='replace')[-300:]}")
        return result

    def op(self, *args, stdin=b"", expect=0, cwd=None, timeout=120):
        result = k.run([self.operator, *args], stdin, cwd or self.desk, expect, timeout)
        return (result.stdout if expect in (0, 3) else result.stderr).decode()

    def reset(self, vm):
        """Ends every node an earlier run left on the VM, by its PID file, and empties /guardian."""
        self.ssh(vm, REMOTE_IDENTITY + 'for file in /guardian/*/node.pid; do '
                 'if matches; then kill -KILL "$pid" || ! matches || exit 1; fi; done; rm -rf /guardian/*')

    def prepare(self, vm):
        """What a VM needs after every boot: the binaries mounted and the guardian tmpfs."""
        self.ssh(vm, "mkdir -p /pilot/bin && (mountpoint -q /pilot/bin || mount -t 9p -o "
                     "trans=virtio,version=9p2000.L,ro pilotbin /pilot/bin) && "
                     "(mountpoint -q /guardian || (mkdir -p /guardian && mount -t tmpfs -o mode=0700,size=64m tmpfs "
                     "/guardian)) && test \"$(stat -f -c %T /guardian)\" = tmpfs")

    def pid_file(self, label, child):
        path = self.pids / f"{label}.pid"
        start = Path(f"/proc/{child.pid}/stat").read_text().rsplit(") ", 1)[1].split()[19]
        boot = Path("/proc/sys/kernel/random/boot_id").read_text().strip()
        path.write_text(f"{child.pid}\n")
        path.with_suffix(".pid.start").write_text(f"{boot}:{start}\n")

    def drop_pid(self, label):
        (self.pids / f"{label}.pid").unlink(missing_ok=True)
        (self.pids / f"{label}.pid.start").unlink(missing_ok=True)


class VmCore(j.Core):
    """bitcoind on guardian VM `vm`: P2P on lan0, RPC on the VM's loopback for its guardian and on
    lan0 for the desk alone. Started and stopped over SSH."""

    def __init__(self, pilot, vm):
        super().__init__(pilot.desk, pilot.inventory, f"core-vm{vm}")
        self.pilot, self.vm = pilot, vm
        self.rpc, self.p2p = PORTS[pilot.network]
        self.backend = {"rpc_addr": f"127.0.0.1:{self.rpc}", "auth": self.auth}
        self.running = False
        self.datadir = "/var/lib/pilot-core"
        self.config = "/run/pilot-core.conf"
        self.fresh = pilot.network == "regtest"

    def __call__(self, method, *params, wallet=""):
        # A scan of the coin set takes many minutes on a loaded host.
        wait = 3600 if method == "scantxoutset" else 60
        client = http.client.HTTPConnection(address(self.vm), self.rpc, timeout=wait)
        try:
            client.request("POST", "/wallet/" + wallet if wallet else "/",
                           json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}, default=float),
                           {"Authorization": "Basic " + self.auth})
            reply = json.loads(client.getresponse().read(), parse_float=Decimal)
        finally:
            client.close()
        if reply.get("error"):
            raise j.RpcFailure(method, reply["error"])
        return reply["result"]

    def mesh(self, lower):
        self.peers = [peer for peer in lower]

    def conf(self):
        section = self.pilot.network
        if section == "regtest":
            peers = "".join(f"addnode={getattr(peer, 'lan', None) or address(peer.vm)}:{self.p2p}\n" for peer in self.peers)
            local = "dnsseed=0\nfixedseeds=0\n"
        else:
            # Public peers over wan0. On lan0 each guardian dials the lower ones and the desk dials
            # all five, and a LAN peer may fetch headers and blocks while this node is still in
            # initial block download, so the LAN syncs from whichever guardian is ahead. The caches
            # fit a 1,536 MiB VM; the transaction index stays, as the node requires it.
            peers = "".join(f"addnode={address(peer.vm)}:{self.p2p}\n" for peer in self.peers if hasattr(peer, "vm"))
            local = ("dbcache=256\nmaxmempool=100\nmaxconnections=16\nshrinkdebugfile=1\n"
                     f"whitelist=download,in,out@{LAN}0/24\n")
        return (f"{section}=1\ntxindex=1\nserver=1\nrpcuser=fixture\nrpcpassword={self.password}\n{local}"
                "minrelaytxfee=0.00002\nfallbackfee=0.0002\n"
                f"[{section}]\nrpcbind=127.0.0.1\nrpcbind={address(self.vm)}\nrpcallowip=127.0.0.1\n"
                f"rpcallowip={DESK}\nrpcport={self.rpc}\nlisten=1\ndiscover=0\nbind={address(self.vm)}:{self.p2p}\n{peers}")

    def start(self):
        # A regtest chain starts over with each run; a signet one is kept.
        fresh = f"rm -rf {self.datadir}/regtest" if self.fresh else ":"
        self.fresh = False
        self.running = True
        command = remote_process(f"{self.datadir}/bitcoind.pid",
                                 f'if matches; then echo "bitcoind is already running" >&2; exit 1; fi; '
                                 f'umask 077; test "$(stat -f -c %T /run)" = tmpfs && '
                                 f'mkdir -p {self.datadir} && {fresh} && '
                                 f'cat > {self.config} || exit 1; '
                                 f'nohup bitcoind -datadir={self.datadir} -conf={self.config} -pid=/run/pilot-core.pid '
                                 f'</dev/null >/run/pilot-core.out 2>&1 & '
                                 'pid=$!; token "$pid" > "$file.start" && printf "%s\\n" "$pid" > "$file"')
        self.pilot.ssh(self.vm, command, stdin=self.conf().encode())
        started = time.monotonic()

        def ready():
            try:
                self.probe()
            except ValueError:
                # bitcoind -daemon returns before the daemon writes its PID file.
                if time.monotonic() - started < 30:
                    return False
                raise
            return self.ready(None)
        until(ready, WARMUP[self.pilot.network], f"bitcoind on guardian-{self.vm}")

    def probe(self):
        """MiB free for the chain on the VM. Raises, with the end of its log, once bitcoind has exited."""
        result = self.pilot.ssh(self.vm, remote_process(f"{self.datadir}/bitcoind.pid",
                                f"matches && df -m --output=avail {self.datadir} | tail -n 1"), expect=None, timeout=15)
        if result.returncode != 0:
            tail = self.pilot.ssh(self.vm, f"tail -n 15 {self.datadir}/{self.pilot.network}/debug.log; "
                                  "tail -n 5 /run/pilot-core.out", expect=None, timeout=15)
            raise ValueError(f"bitcoind on guardian-{self.vm} is not running; its debug.log ends:\n"
                             f"{tail.stdout.decode(errors='replace')}")
        return int(result.stdout)

    def ready(self, _child):
        try:
            if self.pilot.network == "signet":
                return self("getblockchaininfo")["chain"] == "signet"
            return self("getindexinfo", "txindex").get("txindex", {}).get("synced", False)
        except (ConnectionRefusedError, ConnectionResetError, OSError):
            return False
        except j.RpcFailure as error:
            if error.code != -28:
                raise
            return False

    def stop(self, kill=False):
        if not self.running:
            return
        signal_name = "KILL" if kill else "TERM"
        self.pilot.ssh(self.vm, remote_process(f"{self.datadir}/bitcoind.pid",
                       f'if matches; then kill -{signal_name} "$pid" || ! matches || exit 1; '
                       'while matches; do sleep 0.2; done; fi; '
                       f'rm -f "$file" "$file.start" {self.config}'), timeout=300)
        self.running = False

    @property
    def up(self):
        return self.running


class DeskCore(j.Core):
    """The desk's own Bitcoin Core: RPC on the desk's loopback, P2P on lan0. It mines on regtest."""

    def __init__(self, pilot):
        super().__init__(pilot.desk, pilot.inventory, "core-desk")
        self.pilot, self.lan = pilot, DESK
        _, self.p2p = PORTS[pilot.network]
        c.write_private(pilot.keys / "core.auth", f"fixture:{self.password}\n")
        self.flags = ["--core", f"{l.HOST}:{self.rpc}", "--core-auth", pilot.keys / "core.auth"]
        if pilot.network != "regtest":
            self.path = pilot.state / "desk" / "signet-core"
            self.network = ""

    def mesh(self, lower):
        self.network = f"listen=1\ndiscover=0\nbind={DESK}:{self.p2p}\n"
        if self.pilot.network != "regtest":
            # The desk has no public peers: it dials the five guardians on lan0.
            self.network += "".join(f"addnode={address(vm)}:{self.p2p}\n" for vm in range(5))

    def start(self):
        network = self.pilot.network
        config = self.pilot.keys / "bitcoin.conf"
        if network != "regtest":
            self.path.mkdir(mode=0o700, exist_ok=True)
            c.write_private(config, (
                f"signet=1\nrpcuser=fixture\nrpcpassword={self.password}\ntxindex=1\n"
                f"dnsseed=0\nfixedseeds=0\nshrinkdebugfile=1\nminrelaytxfee=0.00002\nfallbackfee=0.0002\n"
                f"[signet]\nrpcbind={l.HOST}\nrpcallowip={l.HOST}\nrpcport={self.rpc}\n"
                f"{self.network}"))
        else:
            self.path.mkdir(mode=0o700, exist_ok=True)
            c.write_private(config, (
                f"regtest=1\nrpcuser=fixture\nrpcpassword={self.password}\ntxindex=1\ndnsseed=0\n"
                "fixedseeds=0\nminrelaytxfee=0.00002\nfallbackfee=0.0002\n"
                f"[regtest]\nrpcbind={l.HOST}\nrpcallowip={l.HOST}\nrpcport={self.rpc}\n{self.network}"))
        self.child = subprocess.Popen([*self.command(), f"-conf={config.resolve()}"], cwd=self.path, env={}, stdout=subprocess.DEVNULL,
                                      stderr=subprocess.DEVNULL, start_new_session=self.pilot.detach)
        self.pilot.pid_file("bitcoind.desk", self.child)
        until(lambda: self.ready(self.child), WARMUP[network], f"the desk's {network} RPC")

    def probe(self):
        """MiB free for the desk's chain. Raises, with the end of its log, once bitcoind has exited."""
        if self.child.poll() is not None:
            log_file = self.path / self.pilot.network / "debug.log"
            tail = []
            if log_file.exists():
                with log_file.open("rb") as debug:
                    debug.seek(-min(log_file.stat().st_size, 16384), os.SEEK_END)
                    tail = debug.read(16384).decode(errors="replace").splitlines()[-15:]
            raise ValueError("the desk's bitcoind is not running; its debug.log ends:\n" + "\n".join(tail))
        return shutil.disk_usage(self.path).free // 2**20

    def ready(self, child):
        self.probe()
        try:
            if self.pilot.network == "regtest":
                return self("getindexinfo", "txindex").get("txindex", {}).get("synced", False)
            return self("getblockchaininfo")["chain"] == "signet"
        except OSError:
            return False
        except j.RpcFailure as error:
            if error.code != -28:
                raise
            return False

    def stop(self, kill=False):
        super().stop(kill)
        self.pilot.drop_pid("bitcoind.desk")


class Chain:
    """The desk's Core and the five VM Cores in one mesh. Mining and time steps are regtest's."""

    def __init__(self, pilot):
        self.pilot = pilot
        self.desk = DeskCore(pilot)
        self.vms = [VmCore(pilot, vm) for vm in range(5)]
        self.daemons = [self.desk, *self.vms]
        self.address = None
        # Funding transactions a signet block has yet to confirm.
        self.unconfirmed = set()

    def __call__(self, method, *params, wallet=""):
        return self.desk(method, *params, wallet=wallet)

    @property
    def regtest(self):
        return self.pilot.network == "regtest"

    def live(self):
        return [daemon for daemon in self.daemons if daemon.up]

    def pool(self):
        return set().union(*(daemon.pool() for daemon in self.live()))

    def synced(self):
        tip = self("getbestblockhash")
        until(lambda: all(daemon("getbestblockhash") == tip for daemon in self.live()), 120,
              "every backend at the desk's tip")

    def mine(self, count=1):
        if not self.regtest:
            height = self("getblockcount")
            until(lambda: self("getblockcount") >= height + count, 3600 * count, f"{count} signet block(s)")
            # A funding transaction can miss the next block; the vault needs it confirmed.
            until(lambda: all(self.confirmed(txid) for txid in self.unconfirmed), 3 * 3600,
                  "the funding transactions confirmed")
            self.unconfirmed.clear()
            return
        # The miner needs every pooled transaction; the others take them in its block. Waiting
        # for relay to every backend would stall after a mock-time step, which delays the
        # miner's announcements.
        pooled = self.pool()
        until(lambda: pooled <= self.desk.pool(), 60, "every pooled transaction at the desk's miner")
        self.desk.mine(count)
        self.synced()

    def confirmed(self, txid):
        return all(self.confirmed_on(daemon, txid) for daemon in self.live())

    @staticmethod
    def confirmed_on(daemon, txid):
        try:
            return daemon.confirmed(txid)
        except j.RpcFailure as error:
            if error.code != -5:
                raise
            return False

    def relay_rate(self):
        """The standalone relay floor in sat/vB, rounded up as the guardians round it."""
        info = self("getmempoolinfo")
        return math.ceil(max(info["mempoolminfee"], info["minrelaytxfee"]) * COIN / 1000)

    def fee(self, txid):
        """What a confirmed transaction paid, and its vsize."""
        row = self("getrawtransaction", txid, 2)
        return int(row["fee"] * COIN), row["vsize"]

    def paid(self, txid):
        """The fee over `txid`'s vsize, checked against the relay floor; a phrase for the record."""
        fee, vsize = self.fee(txid)
        rate = self.relay_rate()
        insist(fee >= rate * vsize, f"{txid} pays {fee} sat for {vsize} vB, under the {rate} sat/vB relay floor")
        return f"{fee} sat for {vsize} vB, at least the {rate} sat/vB relay floor"

    def broadcast(self, txid):
        return txid in self.pool() or (not self.regtest and
                                       any(self.confirmed_on(daemon, txid) for daemon in self.live()))

    @staticmethod
    def progress(daemon):
        """One backend's sync: (synced, blocks, a progress line). Raises once its bitcoind has exited."""
        name = f"guardian-{daemon.vm}" if hasattr(daemon, "vm") else "desk"
        free = daemon.probe()
        try:
            info = daemon("getblockchaininfo")
            index = daemon("getindexinfo", "txindex").get("txindex", {})
            peers = daemon("getconnectioncount")
        except OSError as error:
            return False, 0, f"{name}: RPC not answering ({error.__class__.__name__}), {free} MiB free"
        except j.RpcFailure as error:
            if error.code != -28:
                raise
            return False, 0, f"{name}: starting ({error}), {free} MiB free"
        synced = not info["initialblockdownload"] and index.get("synced", False)
        return synced, info["blocks"] + index.get("best_block_height", 0), (
            f"{name}: height {info['blocks']}/{info['headers']}, verification {float(info['verificationprogress']):.4f}, "
            f"txindex {'synced' if index.get('synced') else index.get('best_block_height', 'none')}, {peers} peers, "
            f"{free} MiB free{'' if synced else ', syncing'}")

    def sync(self):
        """Waits until every live signet backend has left initial block download with its
        transaction index synced. A bitcoind that exits fails the wait at once with the end of its
        debug.log; so does a sync that gains no block in STALL seconds. Each backend's height,
        verification progress, index, peers and free disk are logged every PROGRESS seconds."""
        started = shown = time.monotonic()
        live = self.live()
        meter = [(-1, started)] * len(live)
        with ThreadPoolExecutor(max_workers=6) as probes:
            while True:
                rows = list(probes.map(self.progress, live))
                done = all(synced for synced, _, _ in rows)
                now = time.monotonic()
                if done or now - shown >= PROGRESS:
                    for _, _, line in rows:
                        log(f"sync: {line}")
                    shown = now
                if done:
                    return
                for i, (synced, progress, line) in enumerate(rows):
                    best, moved = meter[i]
                    if progress > best or synced:
                        meter[i] = max(progress, best), now
                    else:
                        insist(now - moved < STALL, f"signet sync stalled for {STALL} s: {line}")
                insist(now - started < SYNC, f"the signet backends did not sync in {SYNC} s")
                time.sleep(10)

    def advance(self, seconds):
        """Median time past moves `seconds` on: mock time and eleven blocks on regtest, waiting
        on signet."""
        if not self.regtest:
            target = self("getblockchaininfo")["mediantime"] + seconds
            until(lambda: self("getblockchaininfo")["mediantime"] >= target, seconds * 4 + 7200,
                  "signet median time past")
            return
        # Only the miner's clock moves: the others take its blocks, whose times stay within the
        # two hours ahead that Bitcoin Core accepts.
        stamp = max(self("getblockchaininfo")["mediantime"], int(time.time())) + seconds
        self("setmocktime", stamp)
        try:
            self.desk.mine(11)
        finally:
            self("setmocktime", 0)
        self.synced()

    def ripen(self, txid, seconds):
        """The coins `txid` made are `seconds` old by median time past, as `refresh plan` needs: ten
        minutes of mock time on regtest; on signet, blocks until the tip's median time past is
        `seconds` past that of the block that confirmed `txid`."""
        if self.regtest:
            self.advance(max(600, seconds))
            return
        def ready():
            for core in self.daemons:
                if not self.confirmed_on(core, txid):
                    return False
                block = core("getrawtransaction", txid, True).get("blockhash")
                if not block or core("getblockchaininfo")["mediantime"] < core("getblockheader", block)["mediantime"] + seconds:
                    return False
            return True

        until(ready, 6 * 3600, "coins old enough to refresh on every backend")

    def start(self):
        """Starts the six backends and, on signet, waits for their sync and opens the desk wallet.
        The caller stops them, also when this raises."""
        for index, daemon in enumerate(self.daemons):
            daemon.mesh(self.daemons[:index])
        for daemon in self.daemons:
            daemon.start()
        if self.regtest:
            self.desk.miner()
            self.address = self.desk.address
        else:
            self.sync()
            if "pilot" not in self("listwallets"):
                method = ("loadwallet" if any(wallet["name"] == "pilot" for wallet in self("listwalletdir")["wallets"])
                          else "createwallet")
                self(method, "pilot")
            self.address = self("getnewaddress", wallet="pilot")
        until(lambda: all(len(d("getpeerinfo")) >= 1 for d in self.daemons), 120, "the backend peer mesh")
        if self.regtest:
            self.synced()

    def stop(self):
        with ExitStack() as cleanup:
            for daemon in self.daemons:
                cleanup.callback(daemon.stop)

    @contextmanager
    def running(self):
        try:
            self.start()
            yield self
        finally:
            self.stop()

    def balance(self):
        """The desk wallet's (spendable, unconfirmed incoming) sats on signet."""
        balances = self("getbalances", wallet="pilot")["mine"]
        return int(balances["trusted"] * COIN), int(balances["untrusted_pending"] * COIN)

    def funding_reserve(self):
        """Allow for a fragmented desk wallet spending all its inputs and returning change."""
        inputs = len(self("listunspent", 0, wallet="pilot"))
        return max(FUND_RESERVE, FUND_RATE * (100 + 150 * inputs))

    def fund(self, descriptor, amount):
        destination = self("deriveaddresses", descriptor)[0]
        if self.regtest:
            return self("sendtoaddress", destination, Decimal(amount) / COIN, wallet="miner")
        # sendtoaddress address amount comment comment_to subtractfee replaceable conf_target
        # estimate_mode avoid_reuse fee_rate: a fixed rate keeps the funding estimate honest.
        txid = self("sendtoaddress", destination, Decimal(amount) / COIN, "", "", False, True, None, "unset", None,
                    FUND_RATE, wallet="pilot")
        self.unconfirmed.add(txid)
        return txid


class Guardian:
    """One guardian on its VM, with host credentials on standard input and a pairing code on the display."""

    def arguments(self):
        vault, vm = self.vault, self.vm
        backend = vault.chain.vms[vm].backend
        option = "--chain-backend" if vm in vault.pilot.rust else "--backend"
        command = [f"--endpoint {address(vm)}:{vault.port}", f"{option} {backend['rpc_addr']}", *vault.pilot.flags]
        typed = base64.b64decode(backend["auth"]) + b"\n"
        if vault.wallet is not None:
            command.append("--escape-credential")
            typed += vault.wallet.credential.encode() + b"\n"
        return " ".join(command), typed

    def __init__(self, vault, vm):
        self.vault, self.vm, self.folder = vault, vm, vault.remote
        pilot = vault.pilot
        args, typed = self.arguments()
        command = (REMOTE_IDENTITY + f"umask 077; mkdir -p {self.folder} && cd {self.folder} && "
                   'token "$$" > node.pid.start && echo $$ > node.pid && '
                   f"exec {pilot.node(vm)} {args} 2> {self.folder}/node.err")
        self.child = l.Node(pilot.ssh_args(vm, command), pilot.desk, typed, env=pilot.env)
        self.code = self.child.line(120).decode().strip()
        setup.code_parts(self.code)
        self.child.follow_display()

    def served(self, node):
        self.child.serving_line(120)

    def kill(self):
        self.vault.pilot.ssh(self.vm, remote_process(f"{self.folder}/node.pid",
                             'if matches; then kill -KILL "$pid" || ! matches || exit 1; fi; rm -f "$file" "$file.start"'))
        self.child.kill()


class Hook:
    """The desk's alert hook: one tab-separated line per call, class first."""

    def __init__(self, folder):
        self.calls = folder / "hook.calls"
        self.path = folder / "hook.sh"
        if not self.path.exists():
            self.path.write_text(f"#!/bin/sh\nprintf '%s\\t%s\\n' \"$1\" \"$BTC_POLICY_ALERT_JSON\" >> "
                                 f"{shlex.quote(str(self.calls.resolve()))}\n")
            self.path.chmod(0o700)

    def seen(self):
        if not self.calls.exists():
            return []
        return [line.split("\t", 1)[0] for line in self.calls.read_text().splitlines()]


class Vault:
    """One sealed vault over the five VMs. Node ids follow the signing keys, which each guardian
    draws on its VM, so node i runs on VM `vms[i]`. With `programs`, the guardians draw again
    until node i runs `programs[i]`."""

    count = 0
    guardian = Guardian

    def __init__(self, pilot, chain, name, *, wallet=None, policy=None, port=None, programs=None):
        Vault.count += 1
        self.pilot, self.chain, self.name = pilot, chain, name
        self.port = port or 7000 + Vault.count
        self.remote = f"/guardian/{name}"
        self.folder = pilot.desk / name
        self.folder.mkdir(mode=0o700)
        self.policy = policy or (k.POLICY | TIMING[pilot.network] | {"refresh_min_interval_secs": 60})
        self.secrets = pilot.keys / name
        self.secrets.mkdir(mode=0o700)
        self.hook = Hook(self.folder)
        self.journal = self.folder / "journal"
        self.journal.write_text("")
        self.log = self.folder / "watch.jsonl"
        self.guardians, self.watching = {}, {}
        pilot.vaults.append(self)
        self.ceremony(wallet, programs)

    def draw(self, coordinator, programs):
        """When a mixed drill requests node order, pair before setup to learn the signing keys."""
        self.members = []
        for vm in range(5):
            self.members.append(self.guardian(self, vm))
        if programs is not None:
            paired = [(setup.Client(member.code, coordinator).pair(), member) for member in self.members]
            self.members = [member for _, member in sorted(paired, key=lambda pair: pair[0]["signing_pubkey"])]
        self.vms = [member.vm for member in self.members]
        self.programs = [self.pilot.program(vm) for vm in self.vms]

    def ceremony(self, wallet, programs):
        pilot, inventory = self.pilot, self.pilot.inventory
        self.wallet = wallet
        self.pins = (b"1" + c.secret(inventory, 8).hex().encode(), b"9" + c.secret(inventory, 8).hex().encode())
        inventory.extend(self.pins)
        self.key = self.secrets / "coordinator.key"
        made = pilot.op("key", "new", "--out", self.key).split()
        coordinator = bytes.fromhex(self.key.read_text())
        inventory.append(coordinator)
        insist(made[:2] == ["pubkey", c.public(coordinator).hex()], "key new")
        self.draw(coordinator, programs)
        while programs not in (None, self.programs):
            for member in self.members:
                member.kill()
                pilot.ssh(member.vm, f"rm -rf {self.remote}")
            self.draw(coordinator, programs)
        self.user_scalar = c.secret(inventory)
        self.recovery = [c.secret(inventory) for _ in range(3)]
        self.escape = c.destination(inventory, self.policy["max_derivation_index"])
        self.hot = hot = c.destination(inventory, self.policy["max_derivation_index"])
        spec = {"network": pilot.network, "user_pubkey": c.public(self.user_scalar).hex(),
                "recovery_pubkeys": [c.public(key).hex() for key in self.recovery], "recovery_timelock": LOCK,
                "coordinator_auth_pubkey": c.public(coordinator).hex(), "escape_descriptor": self.escape.descriptor,
                "hot_allowlist": [hot.descriptor], "policy": self.policy, "read_auth": True,
                "guardians": [member.code for member in self.members]}
        if wallet is not None:
            spec["escape_operator"] = wallet.public
        output = self.folder / "setup"
        read_credentials = self.secrets / "bearers"
        typed = b"yes\nyes\n" + b"".join((pin + b"\n") * 2 for pin in self.pins)
        result = k.setup_run(pilot.operator, pilot.desk, self.key, output, spec, typed,
                             bearer_file=read_credentials, timeout=600)
        insist(result.returncode == 0, f"setup failed: {result.stderr[-1200:]!r}")
        self.sealed = output / "sealed"
        k.run([pilot.verifier, "verify", self.sealed], cwd=pilot.desk)
        self.manifest = json.loads((self.sealed / "manifest.json").read_text())
        by_endpoint = {f"{address(member.vm)}:{self.port}": member for member in self.members}
        self.members = [by_endpoint[row["transport_endpoints"][0]] for row in self.manifest["nodes"]]
        self.vms = [member.vm for member in self.members]
        self.programs = [pilot.program(vm) for vm in self.vms]
        for row in read_credentials.read_text().splitlines():
            inventory.append(bytes.fromhex(row.split()[1]))
        self.user = self.holder("signer", self.user_scalar)
        self.cold = [self.holder(f"cold-{index}", scalar) for index, scalar in enumerate(self.recovery)]
        pilot.step("setup", f"vault {self.name}: the coordinator saw all five guardians serving under one attempt "
                   f"(nodes on VMs {self.vms}); btc-policy-verify accepts the public set")

    def holder(self, name, scalar):
        (self.secrets / name).mkdir(mode=0o700)
        c.write_private(self.secrets / name / "key", scalar.hex() + "\n")
        return self.secrets / name / "key"

    def start(self, nodes=range(5)):
        for node in nodes:
            self.members[node].served(node)
            self.guardians[node] = self.members[node]

    def kill(self, *nodes):
        for node in nodes:
            self.guardians.pop(node).kill()

    def stop(self):
        """Ends every guardian of the vault, started or not, and every submission that still watches."""
        for sent in self.watching.values():
            sent.kill()
        self.watching.clear()
        self.guardians.clear()
        with ExitStack() as cleanup:
            for member in self.members:
                cleanup.callback(member.kill)

    def op(self, words, *args, **named):
        return self.pilot.op(*words.split(), "--sealed", self.sealed, *args, **named)

    def status(self, expect, phrase="", seconds=60):
        seen = []

        def reached():
            result = subprocess.run([str(self.pilot.operator), "status", "--sealed", str(self.sealed), "--key",
                                     str(self.key), "--journal", str(self.journal)], env={}, cwd=self.pilot.desk,
                                    capture_output=True, timeout=120)
            seen[:] = [result.stdout.decode()]
            return result.returncode == expect and phrase in seen[0]

        until(reached, seconds, f"status to exit {expect} and report {phrase!r}")
        return seen[0]

    def rust_nodes(self):
        return [node for node, vm in enumerate(self.vms) if vm in self.pilot.rust]

    def healthy(self, seconds=None):
        """Waits until every guardian is well. On signet each one first scans the whole coin set."""
        seen = [None, ""]

        def reached():
            result = self.status_result()
            seen[:] = [result.returncode, result.stdout.decode()]
            return all_well(*seen, self.rust_nodes())

        try:
            until(reached, seconds or (60 if self.chain.regtest else 900), "five healthy guardians")
        except ValueError as error:
            raise ValueError(f"{error}; the last status exited {seen[0]}: {seen[1]}") from error
        return "ok" if seen[0] == 0 else "ATTENTION only for the Rust guardians' scan fallback"

    def watch_command(self, *args):
        """`watch` with the vault's log and hook."""
        return [str(a) for a in (self.pilot.operator, "watch", "--sealed", self.sealed, "--key", self.key, "--journal",
                                 self.journal, "--log", self.log, "--on-alert", self.hook.path, *args)]

    def watch(self, *args, expect=None):
        """One `watch --once`; the lines it added."""
        before = self.log.read_text().count("\n") if self.log.exists() else 0
        result = subprocess.run(self.watch_command("--once", *args), env={}, cwd=self.pilot.desk, capture_output=True,
                                timeout=180)
        insist(expect is None or result.returncode == expect, f"watch exited {result.returncode}: {result.stderr[-300:]}")
        return [json.loads(line) for line in self.log.read_text().splitlines()[before:]]

    def watch_until(self, wanted, seconds=90, *args):
        """Polls with `watch --once` until the lines since the first poll raise every class in `wanted`."""
        lines = []

        def reached():
            lines.extend(self.watch(*args))
            raised = {(line["class"], line["key"]) for line in lines if line["state"] == "raised"}
            return all(sum(alert_class == kind for alert_class, _ in raised) >= count for kind, count in wanted.items())

        until(reached, seconds, f"watch to raise {wanted}")
        return lines

    def fund(self, amount):
        return self.chain.fund(self.manifest["vault_descriptor"], amount)

    def sign(self, key, *paths):
        self.op("test-sign", "--key", key, *(part for path in paths for part in ("--psbt", path)))

    def plan(self, name, amount):
        """The Hot and Escape PSBTs of a spend, signed by the user. Returns their folder and txids."""
        out = self.folder / name
        payee, = self.chain("deriveaddresses", self.manifest["hot_allowlist"][0], [0, 0])
        planned = self.op("spend plan", *self.chain.desk.flags, "--destination", payee, "--amount", amount, "--out", out)
        self.sign(self.user, out / "hot.psbt", out / "escape.psbt")
        return out, k.planned(planned)

    def refresh(self, name):
        """The signed file of a Refresh that takes one batch, and its txid. The coins must be old enough: a
        minute of interval and as much margin."""
        out = self.folder / name
        (batch, txid), = k.planned(self.op("refresh plan", *self.chain.desk.flags, "--out", out)).items()
        self.sign(self.user, out / batch)
        return out / batch, txid

    def submit(self, words, txid, *args, journal=None, stdin=b""):
        """The report of one submission of `txid`. The command goes on watching until `released` or `stop`."""
        # The VMs' clocks may be behind the desk's, and a guardian refuses an expiry past its own clock and the age.
        ttl = () if words == "freeze" else ("--valid-secs", self.policy["max_commitment_age_secs"] - 60)
        sent = k.Submission([self.pilot.operator, *words.split(), "--sealed", self.sealed, "--key", self.key,
                             *self.chain.desk.flags, "--journal", journal or self.journal, "--watch-grace-secs", 300,
                             *ttl, *args], stdin, self.pilot.desk)
        if earlier := self.watching.pop(txid, None):
            earlier.kill()
        self.watching[txid] = sent
        return sent.reply

    def spend(self, name, amount, pin, *, node=0, save=False, journal=None, planned=None):
        out, txids = planned or self.plan(name, amount)
        reply = self.submit("spend submit", txids["hot.psbt"], "--hot", out / "hot.psbt", "--escape", out / "escape.psbt",
                            "--node", node, *(("--save", out / "signed.json") if save else ()), journal=journal,
                            stdin=b"SPEND\n" + pin + b"\n")
        return reply, txids["hot.psbt"], txids["escape.psbt"]

    def freeze(self, name, hot, node=0):
        """The saved request of the spend `name` again, under the second PIN."""
        return self.submit("freeze", hot, "--request", self.folder / name / "signed.json", "--node", node,
                           stdin=b"SPEND\n" + self.pins[1] + b"\n")

    def silent(self, txid, seconds, what):
        """`txid` stays out of every mempool and every public signet block for `seconds`. Returns what was
        measured, for a record."""
        end, checks = time.monotonic() + seconds, 0
        while time.monotonic() < end:
            insist(not self.chain.broadcast(txid), f"{what} left early")
            checks += 1
            time.sleep(1)
        return f"broadcast at none of {checks} checks over {seconds} s"

    def released(self, txid, seconds, what):
        until(lambda: self.chain.broadcast(txid), seconds, what)
        if not self.chain.confirmed_on(self.chain.desk, txid):
            self.chain.mine()
        until(lambda: self.chain.confirmed(txid), 3600, f"{what} confirmed")
        # The submission sees it on the desk's Bitcoin Core at its next look and exits 0.
        if sent := self.watching.pop(txid, None):
            sent.end()

    def status_result(self):
        return subprocess.run([str(self.pilot.operator), "status", "--sealed", str(self.sealed), "--key", str(self.key),
                               "--journal", str(self.journal)], env={}, cwd=self.pilot.desk, capture_output=True,
                              timeout=120)

    def status_text(self):
        return self.status_result().stdout.decode()

    def everywhere(self, count=5, seconds=30):
        """`count` guardians list the one pending commitment: its relay is done."""
        until(lambda: self.status_text().count("pending 1") >= count, seconds, "the commitment on every guardian")

    def lockdowns(self, count, seconds=120):
        """At least `count` guardians report Lockdown. Returns the status text that showed it."""
        def reached():
            text = self.status_text()
            return text if text.count("LOCKED DOWN") >= count else None
        return until(reached, seconds, f"{count} guardians locked down")

    def locked(self, count, seconds=90):
        return self.status(3, f"FROZEN: {count} guardians are locked down", seconds)


class EscapeWallet:
    """The escape wallet on the desk: its credential, its TLS seed, a Core wallet with the escape
    keys, and `escape-wallet serve` listening on lan0."""

    def __init__(self, pilot, name):
        self.pilot, self.folder, self.port = pilot, pilot.keys / name, l.port()
        self.core_wallet = name if pilot.network == "regtest" else f"{name}-{pilot.desk.name}"
        made = pilot.op("escape-wallet", "init", "--out", self.folder)
        self.credential = (self.folder / "credential.hex").read_text().strip()
        pilot.inventory.extend(bytes.fromhex((self.folder / part).read_text().strip())
                               for part in ("credential.hex", "tls-seed.hex"))
        self.public = {"endpoint": f"{DESK}:{self.port}", "recipient": 1, "tls_pubkey_hex": made.split()[1]}

    def serve(self, chain, sealed):
        child = l.Node([self.pilot.operator, "escape-wallet", "serve", "--sealed", sealed, "--credential",
                        self.folder / "credential.hex", "--tls-seed", self.folder / "tls-seed.hex", *chain.desk.flags,
                        "--wallet", self.core_wallet, "--package-feerate", "5", "--max-child-fee", "100000"],
                       self.pilot.desk)
        insist(json.loads(child.line())["event"] == "serving", "the escape wallet did not start serving")
        self.pilot.pid_file("btc-policy-operator.escape", child.process)
        return child


def netem(pilot, vms, spec):
    if spec:
        for vm in vms:
            pilot.ssh(vm, f"tc qdisc replace dev lan0 root netem {spec}")
    else:
        with ExitStack() as cleanup:
            for vm in vms:
                cleanup.callback(pilot.ssh, vm, 'qdiscs=$(tc qdisc show dev lan0) && '
                                 'if printf "%s\n" "$qdiscs" | grep -q "^qdisc netem .* root"; '
                                 'then tc qdisc del dev lan0 root; fi')


def partition(pilot, cut, peers):
    """Drops every packet between the VMs in `cut` and the guardian VMs in `peers`; the desk stays
    reachable. An empty `peers` heals."""
    if not peers:
        with ExitStack() as cleanup:
            for vm in cut:
                cleanup.callback(pilot.ssh, vm, 'tables=$(nft list tables) && '
                                 'if printf "%s\n" "$tables" | grep -qx "table inet pilot"; '
                                 'then nft delete table inet pilot; fi')
        return
    for vm in cut:
        others = ", ".join(address(peer) for peer in peers)
        pilot.ssh(vm, "nft -f -", (
            "add table inet pilot\n"
            "add chain inet pilot input { type filter hook input priority 0; }\n"
            "add chain inet pilot output { type filter hook output priority 0; }\n"
            f"add rule inet pilot input ip saddr {{ {others} }} drop\n"
            f"add rule inet pilot output ip daddr {{ {others} }} drop\n"
        ).encode())


def drill_1_and_7(pilot, chain, record_deaths):
    """1: Hot spend, Refresh and the survivors' schedule; 7: deaths, alerts and cold Recovery."""
    a = Vault(pilot, chain, "a")
    hold = a.policy["hold_secs"]
    a.fund(pilot.unit)
    a.fund(pilot.unit // 2)
    chain.mine()
    a.start()
    status = a.healthy()
    insist(a.watch(expect=0) == [], "watch raised an alert on a healthy vault")
    pilot.step("startup", f"five guardians of vault a serve on five VMs over TLS 1.3 on lan0; status: {status}; watch: ok")
    reply, hot, _ = a.spend("spend-1", 3 * pilot.unit // 10, a.pins[0])
    insist(reply.startswith("node 0 accepted"), f"Hot spend: {reply}")
    absent = a.silent(hot, hold - 5, "the Hot spend")
    a.released(hot, 90, "the Hot spend")
    pilot.step("hot-spend", f"{hot} accepted with a Hold of {hold} s; {absent} from its acceptance, then "
               f"broadcast and mined; it paid {chain.paid(hot)}")
    chain.ripen(hot, 2 * a.policy["refresh_min_interval_secs"])
    packet, refresh = a.refresh("refresh-1")
    a.submit("refresh submit", refresh, "--psbt", packet, "--node", 2)
    a.released(refresh, 90, "the Refresh")
    pilot.step("refresh", f"{refresh} consolidated the vault's coins with no PIN and no Hold; it paid "
               f"{chain.paid(refresh)}")
    reply, hot, _ = a.spend("spend-2", pilot.unit // 10, a.pins[0], node=4)
    insist(reply.startswith("node 4 accepted"), f"survivor Hot: {reply}")
    a.everywhere()
    a.kill(4)
    absent = a.silent(hot, hold - 5, "the survivors' Hot")
    a.released(hot, 120, "the Hot after its accepting guardian died")
    pilot.step("hot-survivors", f"{hot} accepted by node 4, which was then killed in Hold; {absent} from "
               "the kill, then broadcast and mined with the four survivors up")
    if not record_deaths:
        a.stop()
        return
    pilot.drill = 7
    lines = a.watch_until({"GUARDIAN_UNREACHABLE_OR_STALE": 1, "QUORUM_LOSSES_REDUCED": 1})
    insist(any(line["level"] == "1 lost" for line in lines) and "GUARDIAN_UNREACHABLE_OR_STALE" in a.hook.seen(),
           f"one loss: {lines}")
    reply, hot, _ = a.spend("spend-3", pilot.unit // 10, a.pins[0], node=4)
    insist(reply.startswith("node 0 accepted after no answer from [4]"), f"failover: {reply}")
    a.released(hot, hold + 60, "the Hot with one guardian lost")
    pilot.step("one-lost", f"watch raised GUARDIAN_UNREACHABLE_OR_STALE and QUORUM_LOSSES_REDUCED (1 lost) and ran "
               f"the hook; the request went on past the dead guardian; {hot} mined", "attention-reported")
    a.kill(3)
    lines = a.watch_until({"QUORUM_LOSSES_REDUCED": 1})
    insist(any(line["level"] == "2 lost" for line in lines), f"two losses: {lines}")
    reply, hot, _ = a.spend("spend-4", pilot.unit // 10, a.pins[0], node=0)
    a.released(hot, hold + 60, "the Hot with two guardians lost")
    pilot.step("two-lost", f"watch raised QUORUM_LOSSES_REDUCED (2 lost); three guardians still released {hot}",
               "attention-reported")
    a.kill(2)
    lines = a.watch_until({"QUORUM_LOSSES_REDUCED": 1})
    insist(any(line["level"] == "quorum lost" for line in lines), f"quorum loss: {lines}")
    a.stop()
    pilot.step("quorum-lost", "watch raised QUORUM_LOSSES_REDUCED (quorum lost); every guardian process is then dead",
               "attention-reported")
    packet, final = a.folder / "recovery.psbt", a.folder / "recovery.hex"
    plan = ("recover plan", *chain.desk.flags, "--to", chain.address, "--fee", pilot.recovery_fee, "--out", packet)
    refused = a.op(*plan, expect=1)
    insist("cannot move yet" in refused, f"early Recovery: {refused}")
    chain.advance((LOCK & 0xFFFF) * 512 + 60)
    txid = re.search(r"^recovery ([0-9a-f]{64}) ", a.op(*plan), re.M)[1]
    finalize = ("recover finalize", *chain.desk.flags, "--psbt", packet, "--out", final)
    a.sign(a.cold[0], packet)
    a.sign(a.cold[2], packet)
    sent = a.op(*finalize, "--broadcast", "yes")
    insist(f"broadcast {txid}" in sent, f"Recovery: {sent}")
    chain.mine()
    until(lambda: chain.confirmed(txid), 3600, "the Recovery confirmed")
    pilot.step("recovery", f"two cold keys and no guardian: refused before the 2,048 s lock, then {txid} confirmed")


def drill_2(pilot, chain):
    cv = Vault(pilot, chain, "c")
    cv.fund(pilot.unit)
    chain.mine()
    cv.start()
    normal = "node 3 accepted"
    reply, hot, escape = cv.spend("spend-1", pilot.unit // 10, cv.pins[1], node=3)
    insist(reply.startswith(normal), f"Duress answer: {reply}")
    cv.locked(5)
    lines = cv.watch_until({"LOCKED_DOWN": 5})
    pilot.step("duress-lockdown", "a spend under the Duress PIN got the Normal answer; five guardians locked down; "
               f"watch raised LOCKED_DOWN {sum(line['class'] == 'LOCKED_DOWN' for line in lines)} times",
               "attention-reported")
    policy = cv.policy
    cv.released(escape, policy["duress_delay_secs"] + policy["combine_slack_secs"] + 60, "the standalone Escape")
    insist(not chain.broadcast(hot), "the Duress Hot left the federation")
    cv.stop()
    pilot.step("standalone-escape", f"the Escape {escape} was broadcast by the guardians and mined; the Hot never left")


def drill_3(pilot, chain):
    wallet = EscapeWallet(pilot, "escape-b")
    b = Vault(pilot, chain, "b", wallet=wallet)
    k.escape_keys(chain.desk, wallet.core_wallet, b.escape)
    b.fund(k.SMALL * chain.desk.rate())
    chain.mine()
    listener = wallet.serve(chain, b.sealed)
    try:
        b.start()
        reply, hot, escape = b.spend("spend-1", 1000, b.pins[0], save=True)
        frozen_at = time.time()
        frozen = b.freeze("spend-1", hot)
        insist(reply == frozen, f"the freeze answer differs: {frozen!r} after {reply!r}")
        b.locked(5)
        event = {"event": "refused"}
        deadline = time.monotonic() + b.policy["duress_delay_secs"] + b.policy["combine_slack_secs"] + 60
        while event["event"] != "package":
            event = json.loads(listener.line(max(1, deadline - time.monotonic())))
        packaged = time.time() - frozen_at
        insist(event["parent"] == escape and not chain.broadcast(hot), "the Escape package")
        chain.desk("generatetoaddress", 1, chain.address) if chain.regtest else None
        until(lambda: all(chain.confirmed_on(chain.desk, txid) for txid in (escape, event["child"])), 3600,
              "the Escape package confirmed")
        confirmed = time.time() - frozen_at
        fee, vsize = chain.fee(escape)
        floor = b.policy["escape_feerate_floor"]
        minrelay = chain("getmempoolinfo")["minrelaytxfee"] * COIN / 1000
        insist(floor * vsize <= fee < minrelay * vsize,
               f"the Escape paid {fee} sat for {vsize} vB: not between the sealed {floor} sat/vB floor "
               f"and the {minrelay} sat/vB minimum relay fee")
    finally:
        listener.kill()
        pilot.drop_pid("btc-policy-operator.escape")
        b.stop()
    delay = b.policy["duress_delay_secs"]
    pilot.step("escape-package", f"the below-floor Escape {escape} went to escape-wallet serve over TLS 1.3 about "
               f"{packaged - delay:.0f} s after T (T = the freeze + duress_delay_secs {delay}; export window "
               f"({b.policy['delivery_horizon_secs']}, {b.policy['combine_slack_secs']}] s after T); its child "
               f"{event['child']} paid for both; confirmed about {confirmed - delay:.0f} s after T. The Escape paid "
               f"{fee} sat for {vsize} vB: at least the sealed {floor} sat/vB, under the {minrelay} sat/vB relay floor")


def drill_4(pilot, chain):
    d = Vault(pilot, chain, "d")
    hold = d.policy["hold_secs"]
    d.fund(pilot.unit)
    d.fund(pilot.unit)
    chain.mine()
    d.start()
    shaped = "delay 200ms 50ms loss 2%"
    try:
        netem(pilot, [d.vms[1]], shaped)
        reply, hot, _ = d.spend("spend-1", pilot.unit // 10, d.pins[0])
        d.silent(hot, hold - 5, "the Hot under netem on one link")
        d.released(hot, 120, "the Hot under netem on one link")
        pilot.step("netem-one", f"netem {shaped} on node 1's lan0: {hot} silent in Hold, then released and mined "
                   "(per_send_deadline_secs 5 and the 10 s read limit are far above the added delay)")
        netem(pilot, d.vms, shaped)
        reply, hot, _ = d.spend("spend-2", pilot.unit // 10, d.pins[0])
        d.silent(hot, hold - 5, "the Hot under netem on every link")
        d.released(hot, 120, "the Hot under netem on every link")
        reply, hot, escape = d.spend("spend-3", pilot.unit // 10, d.pins[1], node=2)
        insist(reply.startswith("node 2 accepted"), f"Duress under netem: {reply}")
        d.locked(5, 120)
        d.released(escape, d.policy["duress_delay_secs"] + d.policy["combine_slack_secs"] + 90, "the Escape under netem")
        insist(not chain.broadcast(hot), "the Duress Hot left under netem")
    finally:
        netem(pilot, range(5), None)
        d.stop()
    pilot.step("netem-all", f"netem {shaped} on all five lan0 links: a Hot silent in Hold then released, and a "
               "Duress spend locked all five guardians down; the Escape was mined and its Hot never left")


def drill_5(pilot, chain):
    e = Vault(pilot, chain, "e")
    e.fund(pilot.unit)
    e.fund(pilot.unit)
    chain.mine()
    e.start()
    cut = [e.vms[3], e.vms[4]]
    rest = [e.vms[0], e.vms[1], e.vms[2]]
    try:
        reply, hot, escape = e.spend("spend-1", pilot.unit // 10, e.pins[0], save=True)
        insist(reply.startswith("node 0 accepted"), f"Hot before the partition: {reply}")
        e.everywhere()
        partition(pilot, cut, rest)
        duress = e.freeze("spend-1", hot, node=1)
        insist(duress.startswith("node 1 accepted"), f"Duress during the partition: {duress}")
        policy = e.policy
        window = policy["hold_secs"] + policy["duress_delay_secs"] + policy["combine_slack_secs"] + 10
        e.silent(hot, window, "the Hot of a partitioned federation")
        status = e.lockdowns(3)
    finally:
        partition(pilot, cut, [])
    e.released(escape, 120, "the Escape after the partition")
    insist(not chain.broadcast(hot), "the Hot left after the partition healed")
    e.stop()
    pilot.step("partition", f"nodes 3 and 4 cut off by nftables from the other guardians while {hot} was in Hold "
               f"and a Duress spend arrived: no Hot broadcast across the {window} s window; the connected guardians "
               "locked down; the Escape went out")


def drill_6(pilot, chain):
    f = Vault(pilot, chain, "f")
    f.fund(pilot.unit)
    chain.mine()
    f.start()
    vm = f.vms[4]
    core = chain.vms[vm]
    reply, hot, escape = f.spend("spend-1", pilot.unit // 10, f.pins[1], node=0)
    core.stop(kill=True)
    try:
        policy = f.policy
        f.released(escape, policy["duress_delay_secs"] + policy["combine_slack_secs"] + 90,
                   "the Escape from four guardians")
        status = f.lockdowns(5)
        line = next(row for row in status.splitlines() if row.startswith("guardian 4 "))
    finally:
        core.start()
        f.stop()
    insist(not chain.broadcast(hot), "the Duress Hot left")
    pilot.step("backend-outage", f"node 4's Bitcoin Core killed before T: node 4 latched Lockdown without it and the "
               f"other four completed the Escape {escape}; node 4 then read: {line}")


def drill_8(pilot, chain):
    g = Vault(pilot, chain, "g")
    g.fund(pilot.unit)
    chain.mine()
    g.start()
    reply, hot, escape = g.spend("spend-1", pilot.unit // 10, g.pins[0], save=True, journal=g.folder / "other-journal")
    accepted = time.monotonic()
    commitment = reply.split("commitment_id ")[1].split()[0]
    lines = g.watch_until({"UNREQUESTED_PENDING_COMMITMENT": 1}, 30)
    alerted = time.monotonic() - accepted
    insist(any(line["key"].startswith("guardian ") for line in lines) and "UNREQUESTED_PENDING_COMMITMENT" in g.hook.seen(),
           f"the unrequested commitment: {lines}")
    g.freeze("spend-1", hot)
    insist(time.monotonic() - accepted < g.policy["hold_secs"], "the freeze came after the Hold")
    g.locked(5)
    g.watch_until({"LOCKED_DOWN": 5})
    policy = g.policy
    g.silent(hot, policy["hold_secs"] + 5, "the unrequested Hot")
    g.released(escape, policy["duress_delay_secs"] + policy["combine_slack_secs"] + 60, "the Escape after the freeze")
    insist(not chain.broadcast(hot), "the unrequested Hot left")
    g.stop()
    pilot.step("unrequested-pending", f"a commitment the journal does not hold ({commitment[:16]}…, Hold "
               f"{policy['hold_secs']} s): a watch run that ended {alerted:.1f} s after the reply to the submission "
               "raised UNREQUESTED_PENDING_COMMITMENT and ran the hook; freeze under the second PIN locked five "
               "guardians down; the Hot never left and the Escape was mined", "attention-reported")


def drill_9(pilot, chain):
    r = Vault(pilot, chain, "r")
    r.start()
    r.healthy()
    node = 2
    vm = r.vms[node]
    r.kill(node)
    again = Guardian(r, vm)
    try:
        paired = setup.Client(again.code, bytes.fromhex(r.key.read_text()))
        paired.pair()
        refused = paired.endorse((r.sealed / "configuration.toml").read_text(), expect=422)
        insist(refused == {"error": "member"}, "replacement guardian endorsed the lost key's configuration")
    finally:
        again.kill()
    pilot.step("restart-refused", f"node {node} killed on guardian-{vm}; its replacement could not endorse its vault",
               "refused-as-expected")
    booted = pilot.ssh(vm, "cat /proc/sys/kernel/random/boot_id").stdout
    pilot.ssh(vm, "systemctl reboot", expect=None)
    until(lambda: pilot.ssh(vm, "cat /proc/sys/kernel/random/boot_id", expect=None).stdout not in (b"", booted), 240,
          f"guardian-{vm} back from its reboot")
    pilot.prepare(vm)
    chain.vms[vm].running = False
    chain.vms[vm].start()
    lines = r.watch_until({"GUARDIAN_UNREACHABLE_OR_STALE": 1})
    insist(any(line["key"] == f"guardian {node}" for line in lines), f"the rebooted guardian: {lines}")
    r.stop()
    pilot.step("reboot-death", f"guardian-{vm} rebooted and node {node}'s key went with its process (ADR-0007); watch raised "
               "GUARDIAN_UNREACHABLE_OR_STALE",
               "fault-demonstrated")


def drill_10(pilot, chain):
    h = Vault(pilot, chain, "h")
    h.fund(pilot.unit)
    h.fund(pilot.unit)
    chain.mine()
    h.start()
    node = 2
    vm = h.vms[node]
    insist(abs(clock_offset(pilot, vm)) < 2, f"guardian-{vm}'s clock was already off before the step")
    # A burst is measured within one run, from the count at its first read. The messages of the spend and of the
    # freeze come after that read.
    watcher = subprocess.Popen(h.watch_command("--interval", 1, "--burst", 1), env={}, cwd=pilot.desk,
                               stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        pilot.ssh(vm, "date -s @$(( $(date +%s) + 900 ))")
        reply, hot, _ = h.spend("spend-1", pilot.unit // 10, h.pins[0], save=True)
        h.silent(hot, 10, "the Hot under a stepped clock")
        insist(not chain.broadcast(hot), "the Hot left early")
        h.freeze("spend-1", hot)
        status = h.lockdowns(3)
        until(lambda: '"class":"CHANNEL_FRESHNESS_REJECT_BURST","state":"raised"' in h.log.read_text(), 60,
              "watch to raise CHANNEL_FRESHNESS_REJECT_BURST")
        lines = [line for line in map(json.loads, h.log.read_text().splitlines()) if line["state"] == "raised"]
    finally:
        watcher.kill()
        watcher.wait()
        pilot.ssh(vm, f"date -s @{time.time():.3f}")
    offset = clock_offset(pilot, vm)
    insist(abs(offset) < 2, f"guardian-{vm}'s clock is {offset:.1f} s off the desk's after the restore")
    h.stop()
    pilot.step("clock-step", f"node {node}'s clock stepped 900 s ahead: watch raised CHANNEL_FRESHNESS_REJECT_BURST "
               f"({[line['key'] for line in lines if line['class'] == 'CHANNEL_FRESHNESS_REJECT_BURST']}); the Hot did "
               f"not leave early; a Duress spend still locked down {status.count('LOCKED DOWN')} guardians; the "
               f"clock was set back to within {abs(offset):.2f} s of the desk's",
               "attention-reported")


def clock_offset(pilot, vm):
    """Seconds guardian VM `vm`'s clock is ahead of the desk's, read halfway through the SSH call."""
    before = time.time()
    remote = float(pilot.ssh(vm, "date +%s.%N").stdout)
    return remote - (before + time.time()) / 2


def drill_11(pilot, chain):
    import f22_pilot
    f22_pilot.audit(pilot, chain, Vault)


def write_record(pilot, path):
    text = json.dumps({"drill": "signet-pilot", "network": pilot.network, **pilot.mixed(), "steps": pilot.record},
                      indent=1) + "\n"
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)
        handle.flush()
        os.fsync(handle.fileno())


def mixed_report(record):
    """The guardian programs and binary hashes of a mixed federation's record, or nothing."""
    if "members" not in record:
        return ""
    return ("| VM | Guardian program |\n| --- | --- |\n"
            + "".join(f"| {vm} | {name} |\n" for vm, name in record["members"].items())
            + "\n| Binary | SHA-256 |\n| --- | --- |\n"
            + "".join(f"| {name} | `{digest}` |\n" for name, digest in record["binaries"].items()) + "\n")


def report(record, path):
    """The markdown of docs/pilot-signet-report.md, filled from a drill record."""
    rows = "\n".join(f"| {row['drill']} | {row['name']} | {row['outcome']} | {row['detail']} |" for row in record["steps"])
    started = min((row["at"] for row in record["steps"]), default=0)
    ended = max((row["at"] for row in record["steps"]), default=0)
    loads = [row["load"][0] for row in record["steps"] if "load" in row]
    load = f" Host load over one minute, at the steps: {min(loads)} to {max(loads)}." if loads else ""
    text = (f"# Pilot drill report\n\nNetwork: {record['network']}. Steps: {len(record['steps'])}. "
            f"Window: {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(started))} to "
            f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(ended))}.{load}\n\n{mixed_report(record)}"
            "| Drill | Step | Outcome | Detail |\n| --- | --- | --- | --- |\n" + rows + "\n")
    Path(path).write_text(text, encoding="utf-8")


def sweep(pilot, chain):
    """Sends what the run's escape and Hot wallets hold to the desk wallet; the txid, or None without a coin."""
    held = [row for vault in pilot.vaults if hasattr(vault, "hot") for row in (vault.escape, vault.hot)]
    if not held:
        return None
    wallet = f"return-{pilot.desk.name}"
    chain("createwallet", wallet, False, True)
    try:
        done = chain("importdescriptors", [{"desc": c.checksum(f"wpkh({k.private(row)})"), "timestamp": pilot.opened,
                                            "range": [0, len(row.scalars) - 2]} for row in held], wallet=wallet)
        insist(all(row["success"] for row in done), "the run's escape and Hot keys were not imported")
        if not chain("listunspent", 1, wallet=wallet):
            return None
        # sendall recipients conf_target estimate_mode fee_rate
        return chain("sendall", [chain.address], None, "unset", FUND_RATE, wallet=wallet)["txid"]
    finally:
        chain("unloadwallet", wallet)


def recover(pilot, chain, vault):
    """Moves every coin of `vault` to the desk wallet by two cold keys; the txid, or None without a coin."""
    packet, final = vault.folder / "return.psbt", vault.folder / "return.hex"
    try:
        # The operator scans the coin set itself.
        planned = vault.op("recover plan", *chain.desk.flags, "--to", chain.address, "--fee", pilot.recovery_fee, "--out",
                           packet, timeout=3600)
    except ValueError as error:
        if "there is nothing to recover" in str(error):
            return None
        raise
    txid = re.search(r"^recovery ([0-9a-f]{64}) ", planned, re.M)[1]
    for key in (vault.cold[0], vault.cold[2]):
        vault.sign(key, packet)
    vault.op("recover finalize", *chain.desk.flags, "--psbt", packet, "--out", final, "--broadcast", "yes", timeout=3600)
    return txid


def give_back(pilot, chain):
    """Returns the run's coins to the desk wallet while their keys still exist, so that the next run can use them.
    A wallet or a vault that fails is named, and the others go on. Returns (detail, all went well)."""
    sent, kept = [], []

    def attempt(name, action, *args):
        try:
            if txid := action(pilot, chain, *args):
                sent.append(f"{name} {txid}")
        except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
            kept.append(f"{name}: {error}")

    chain.mine()
    attempt("the escape and Hot wallets", sweep)
    # The newest coin of a vault is at most as old as the last block: its lock counts from there.
    chain.advance((LOCK & 0xFFFF) * 512 + 60)
    for vault in pilot.vaults:
        if hasattr(vault, "cold"):
            attempt(f"vault {vault.name}", recover, vault)
    for txid in [row.rsplit(" ", 1)[1] for row in sent]:
        chain.unconfirmed.add(txid)
    if sent:
        chain.mine()
    return (f"returned to the desk wallet: {', '.join(sent) or 'nothing'}"
            + (f"; still held by keys that end with this run: {'; '.join(kept)}" if kept else "")), not kept


class Unfunded(ValueError):
    """The desk wallet holds less than the selected drills need."""


def funded(pilot, chain, drills, sync_only):
    """Prints the desk wallet's funding address and what `drills` need at the pilot's unit;
    raises Unfunded when a signet run cannot pay for them."""
    pairs = int(os.environ.get("F22_PILOT_PAIRS", "4")) if 11 in drills else 4
    insist(pairs >= 2, "F22_PILOT_PAIRS must be at least 2")
    reserve = FUND_RESERVE if chain.regtest or not drills else chain.funding_reserve()
    vaults, needed = funding(drills, pilot.unit, pairs, reserve)
    if chain.regtest:
        log(f"funding: the drills fund vaults with {sbtc(vaults)} BTC from the desk's regtest miner")
        return
    spendable, pending = chain.balance()
    log(f"funding: send valueless signet coins to the desk wallet 'pilot' at {chain.address}")
    log(f"funding: drills {','.join(map(str, drills)) or 'none'} at --unit-sats {pilot.unit} need {sbtc(needed)} "
        f"sBTC ({sbtc(vaults)} into vaults and {sbtc(needed - vaults)} for the wallet's fees); the wallet holds "
        f"{sbtc(spendable)} sBTC spendable and {sbtc(pending)} sBTC unconfirmed")
    if spendable < needed and not sync_only:
        raise Unfunded(f"the desk wallet holds {sbtc(spendable)} of the {sbtc(needed)} sBTC the drills need: fund "
                       f"{chain.address} with at least {sbtc(needed - spendable)} sBTC, wait for a confirmation and "
                       "repeat the command with the same state folder")


def soaking(state):
    """The soak whose vault serves in this pilot, if any: its guardians would be reset."""
    record = state / "soak" / "state.json"
    return record.parent.exists() and (not record.exists() or json.loads(record.read_text()).get("stopped") is None)


def run(args):
    inventory = []
    insist(not soaking(args.state_dir), "a soak vault serves in this pilot: run soak.py stop first")
    need_rust(args.state_dir, args.rust_members)
    pilot = Pilot(args.state_dir, args.network, inventory, args.network == "regtest", args.unit_sats,
                  rust=args.rust_members)
    for vm in range(5):
        pilot.prepare(vm)
        pilot.reset(vm)
    wanted = sorted(set(args.drills))
    if 9 in wanted:
        wanted = [d for d in wanted if d != 9] + [9]
    chain = Chain(pilot)
    failure = None
    with chain.running():
        pilot.step("chain", f"the desk's Bitcoin Core and one per guardian VM on {args.network}, meshed over lan0")
        funded(pilot, chain, wanted, args.sync_only)
        if args.sync_only:
            log("drills: --sync-only: the backends are synced and the desk wallet is open; no drill ran")
            return
        try:
            for number in wanted:
                pilot.drill = number
                if number == 7 and 1 in wanted:
                    continue
                if number in (1, 7):
                    drill_1_and_7(pilot, chain, 7 in wanted)
                else:
                    globals()[f"drill_{number}"](pilot, chain)
            pilot.drill = 0
            files = c.scan_evidence(pilot.desk, inventory, excluded=SCAN_EXCLUDED)[0]
            pilot.step("secret-scan", f"{files} desk files hold none of the {len(inventory)} scalars, PINs and "
                       "credentials of the run")
        except (ValueError, OSError, KeyError, IndexError, subprocess.SubprocessError) as error:
            pilot.step("failure", str(error), "FAILED")
            failure = f"{error} (after {len(pilot.record) - 1} recorded steps)"
        finally:
            for vault in pilot.vaults:
                vault.stop()
        pilot.drill = 0
        try:
            detail, whole = give_back(pilot, chain)
        except (ValueError, OSError, subprocess.SubprocessError) as error:
            detail, whole = f"the run's coins were not returned: {error}", False
        pilot.step("coins-returned", detail, "ok" if whole else "attention-reported")
    write_record(pilot, args.record)
    if args.report:
        report(json.loads(args.record.read_text()), args.report)
    if failure is not None:
        raise ValueError(failure)
    log(f"drills: PASS, {len(pilot.record)} steps recorded in {args.record}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--state-dir", type=Path, required=True)
    parser.add_argument("--network", choices=("regtest", "signet"), default="regtest")
    parser.add_argument("--drills", default=",".join(map(str, ALL)),
                        help="comma-separated drill numbers, or 'smoke' for 1,4,5,8,9")
    parser.add_argument("--unit-sats", type=int,
                        help=f"sats per unit of the drills' amounts (default {UNIT['regtest']} on regtest, "
                             f"{UNIT['signet']} on signet; at least {MIN_UNIT})")
    parser.add_argument("--sync-only", action="store_true",
                        help="sync the backends, open the desk wallet, print what the drills need, run no drill")
    parser.add_argument("--rust-members", type=rust_members, default=(), metavar="VM,...",
                        help="VMs, 0 to 4, whose guardians run btc-policy-node-rs --v2 (default none)")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if not args.sync_only and args.record is None:
        parser.error("--record is required unless --sync-only is given")
    args.state_dir = args.state_dir.resolve()
    try:
        args.drills = (SMOKE if args.drills == "smoke" else
                       tuple(int(part) for part in args.drills.split(",") if part.strip()))
        insist(set(args.drills) <= set(ALL), "drills are numbered 1 to 11")
        insist(args.drills or args.sync_only, "name at least one drill, or give --sync-only")
        with pilot_lock(args.state_dir):
            run(args)
    except Unfunded as error:
        print(f"drills: NOT FUNDED: {error}", file=sys.stderr, flush=True)
        raise SystemExit(3)
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"drills: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
