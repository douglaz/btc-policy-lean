"""The Survivor soak: one vault whose five guardians, six Bitcoin Core instances and `watch`
keep running between commands, for as long as the soak lasts.

Runs inside the desk namespace of a pilot that deploy/pilot/up.sh booted:

    deploy/pilot/desk.sh --state-dir DIR python3 -I deploy/pilot/soak.py init --state-dir DIR \\
        [--network regtest|signet] [--unit-sats N] [--name survivor] [--rust-members 0,1]
    deploy/pilot/desk.sh --state-dir DIR python3 -I deploy/pilot/soak.py check --state-dir DIR \\
        [--spend] [--refresh]
    deploy/pilot/desk.sh --state-dir DIR python3 -I deploy/pilot/soak.py status --state-dir DIR
    deploy/pilot/desk.sh --state-dir DIR python3 -I deploy/pilot/soak.py stop --state-dir DIR

init starts and syncs the six Bitcoin Core instances, seals the vault on the five VMs with the
single-session ceremony (each guardian draws its key and reads its PINs in one process, endorses
its template and starts in that same process), funds it with three units and starts `watch`
with its log and alert hook. A guardian reads its PINs from a FIFO on its VM's tmpfs, so they
pass through no file, and it outlives the SSH session that started it. Everything init starts
keeps running when it returns. --rust-members picks the VMs that run btc-policy-node-rs, as in
drills.py; the soak's record keeps the choice for the other commands.

check reads every guardian process, `status`, the chain and the `watch` log, and fails on any
alert `watch` raised since the previous checkpoint. --refresh sends one Refresh and --spend one Hot spend of a twentieth
of a unit, each waited for until mined; with both, the Refresh goes first. Each check appends
one JSON line to DIR/soak/log.jsonl and rewrites DIR/soak/report.md.

status prints the vault's age, its checkpoints, the alerts and which processes run. stop ends
`watch`, the guardians and the six Bitcoin Core instances, writes the retirement plan of what
the vault still holds, scans the soak's folder for every scalar, PIN and credential of the soak, as the
drills do, and writes the final report. A secret found there makes stop fail. So does a soak whose
secrets are not on record, which stop cannot scan for: it ends everything and records NOT SCANNED.

The operator's keys, PINs and Bitcoin Core RPC credentials are kept in tmpfs.
"""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
from types import SimpleNamespace

sys.dont_write_bytecode = True
sys.path[:0] = [str(Path(__file__).resolve().parent)]
import drills as d  # noqa: E402
from drills import insist, log, until  # noqa: E402

PORT = 7100
COINS = 3
WATCH = "btc-policy-operator.soak-watch"


def utc(stamp):
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(stamp))


def span(seconds):
    seconds = int(seconds)
    return f"{seconds // 86400}d {seconds % 86400 // 3600}h {seconds % 3600 // 60}m"


class Recorded:
    """A process the soak started, known by its PID file and recorded start time."""

    def __init__(self, pids, label):
        self.file = pids / f"{label}.pid"

    def identity(self, pid=None):
        try:
            recorded = int(self.file.read_text())
            if recorded <= 0 or (pid is not None and recorded != pid):
                return None
            pid = recorded
            token = self.file.with_suffix(".pid.start").read_text().strip()
            fields = Path(f"/proc/{pid}/stat").read_text().rsplit(") ", 1)[1].split()
            boot = Path("/proc/sys/kernel/random/boot_id").read_text().strip()
        except (OSError, ValueError, IndexError):
            return None
        return pid if fields[0] != "Z" and f"{boot}:{fields[19]}" == token else None

    def poll(self):
        return None if self.identity() else 1

    def stop(self, seconds):
        self.send(signal.SIGTERM)
        if self.identity():
            end = time.monotonic() + seconds
            while self.identity() and time.monotonic() < end:
                time.sleep(0.5)
            if self.identity():
                self.send(signal.SIGKILL)
                until(lambda: self.identity() is None, 30, f"{self.file.name} to stop")
        self.file.unlink(missing_ok=True)
        self.file.with_suffix(".pid.start").unlink(missing_ok=True)

    def send(self, sig):
        if not (pid := self.identity()):
            return
        try:
            fd = os.pidfd_open(pid)
            try:
                if self.identity(pid):
                    signal.pidfd_send_signal(fd, sig)
            finally:
                os.close(fd)
        except ProcessLookupError:
            pass


class SoakGuardian(d.Guardian):
    """A guardian that outlives the SSH session that started it. Its PINs reach its standard input
    through a FIFO on the VM's tmpfs, and what it prints goes to node.out there."""

    def __init__(self, vault, vm, attach=False):
        self.vault, self.vm, self.folder, self.child = vault, vm, vault.remote, None
        if attach:
            return
        pilot, folder = vault.pilot, vault.remote
        typed = b"".join(pin + b"\n" for pin in vault.pins)
        pilot.ssh(vm, d.REMOTE_IDENTITY +
                  f"ulimit -c 0; umask 077; mkdir -p {folder} && cd {folder} && mkfifo pins || exit 1; "
                  "trap 'rm -f pins' EXIT; "
                  f"nohup {pilot.node(vm)} --ceremony {folder} {' '.join(pilot.flags)} < pins > node.out 2> node.err & "
                  'pid=$!; token "$pid" > node.pid.start && printf "%s\\n" "$pid" > node.pid && '
                  "timeout 30 sh -c 'cat > pins'", stdin=typed)
        self.bundle = until(self.printed_bundle, 600, f"guardian-{vm}'s public bundle")
        insist(set(self.bundle) == {"signing_pubkey", "channel_pubkey"}, "the public bundle names more than its keys")

    def printed_bundle(self):
        insist(self.alive(), f"the guardian on guardian-{self.vm} exited during the ceremony")
        try:
            return json.loads(self.text("bundle.json"))
        except ValueError:
            return None

    def text(self, name):
        return self.vault.pilot.ssh(self.vm, f"cat {self.folder}/{name}", expect=None).stdout.decode(errors="replace")

    def served(self, node):
        until(lambda: self.text("node.out").endswith("serving point reached\n"), 120,
              f"node {node} on guardian-{self.vm} to reach its serving point")
        return [line.encode() + b"\n" for line in self.text("node.out").split("}\n", 1)[1].splitlines()]

    def alive(self):
        return self.vault.pilot.ssh(self.vm, d.remote_process(f"{self.folder}/node.pid", "matches"),
                                   expect=None, timeout=15).returncode == 0

    def kill(self):
        self.vault.pilot.ssh(self.vm, d.remote_process(f"{self.folder}/node.pid",
                             'if matches; then kill -KILL "$pid" || ! matches || exit 1; '
                             f'while matches; do sleep 0.2; done; fi; rm -rf {self.folder}'), timeout=30)


class SoakVault(d.Vault):
    guardian = SoakGuardian


def complete_lines(path):
    """The writer of a live log may be halfway through its last line."""
    if not path.exists():
        return []
    return path.read_text(encoding="utf-8").split("\n")[:-1]


class Soak:
    """The soak's record under DIR/soak and the live pilot it describes."""

    def __init__(self, state):
        self.state = state
        self.folder = state / "soak"
        self.record = self.folder / "state.json"
        self.log = self.folder / "log.jsonl"
        # The secrets init recorded once the vault was sealed. Opening the pilot draws others, which nothing uses.
        self.inventory = []

    @property
    def ram(self):
        stat = self.folder.stat()
        return Path("/dev/shm") / f"btc-policy-soak-{stat.st_dev}-{stat.st_ino}"

    @property
    def secrets(self):
        return self.ram / "soak.json"

    def rows(self):
        return [json.loads(line) for line in complete_lines(self.log)]

    def append(self, row):
        d.c.write_private(self.log, "\n".join([*complete_lines(self.log), json.dumps(row, sort_keys=True)]) + "\n")

    def save(self):
        d.c.write_private(self.record, json.dumps(self.facts, indent=1, sort_keys=True) + "\n")

    def load(self):
        insist(self.record.exists(), f"no soak record in {self.folder}: run soak.py init first")
        self.facts = json.loads(self.record.read_text())
        insist(re.fullmatch(r"[a-z][a-z0-9-]{0,31}", self.facts["name"]), "the soak record has an invalid name")

    def open(self, attach=False):
        """Open the pilot and chain, and optionally attach to the completed ceremony."""
        facts = self.facts
        self.pilot = d.Pilot(self.state, facts["network"], [], facts["network"] == "regtest", facts["unit"],
                             desk=self.folder, keys=self.ram, rust=facts.get("rust_members", ()))
        self.chain = d.Chain(self.pilot)
        if not attach:
            return
        insist(self.secrets.is_file(), "the soak's credentials are missing from tmpfs")
        secrets = json.loads(self.secrets.read_text())
        self.inventory = [bytes.fromhex(value) for value in secrets.get("inventory", ())]
        desk = self.chain.desk
        desk.rpc, desk.address = facts["desk_rpc"], facts.get("miner")
        self.chain.address = facts.get("miner")
        for core, password in zip(self.chain.daemons, secrets["cores"]):
            core.password = password
            core.auth = d.base64.b64encode(f"fixture:{password}".encode()).decode()
        d.c.write_private(self.pilot.keys / "core.auth", f"fixture:{desk.password}\n")
        desk.flags = ["--core", f"{d.l.HOST}:{desk.rpc}", "--core-auth", self.pilot.keys / "core.auth"]
        desk.child = Recorded(self.pilot.pids, "bitcoind.desk")
        for core in self.chain.vms:
            core.backend["auth"], core.running, core.fresh = core.auth, True, False
        self.vault = self.attach(secrets)

    def attach(self, secrets):
        """The sealed vault init made, without a new ceremony."""
        facts, pilot = self.facts, self.pilot
        vault = SoakVault.__new__(SoakVault)
        vault.pilot, vault.chain, vault.name, vault.port = pilot, self.chain, facts["name"], facts["port"]
        vault.remote = f"/guardian/{vault.name}"
        vault.folder = pilot.desk / vault.name
        vault.secrets = pilot.keys / vault.name
        vault.hook, vault.journal, vault.log = d.Hook(vault.folder), vault.folder / "journal", vault.folder / "watch.jsonl"
        vault.sealed = vault.folder / "ceremony" / "assembly" / "sealed"
        vault.manifest = json.loads((vault.sealed / "manifest.json").read_text())
        vault.policy = facts["policy"]
        vault.key, vault.user = vault.secrets / "coordinator.key", vault.secrets / "signer" / "key"
        vault.cold = [vault.secrets / f"cold-{index}" / "key" for index in range(3)]
        vault.pins = tuple(pin.encode() for pin in secrets["pins"])
        vault.vms = facts["vms"]
        vault.members = [SoakGuardian(vault, vm, attach=True) for vm in vault.vms]
        vault.guardians = dict(enumerate(vault.members))
        return vault

    def watch(self):
        return Recorded(self.pilot.pids, WATCH)

    def cleanup(self, *, attached=False):
        """Try all processes even if one VM is unreachable, and keep state for retry on failure."""
        pilot, chain = self.pilot, self.chain
        vault = getattr(self, "vault", None) or SimpleNamespace(pilot=pilot, remote=f"/guardian/{self.facts['name']}")
        with ExitStack() as cleanup:
            if attached:
                cleanup.callback(Recorded(pilot.pids, "bitcoind.desk").stop, 300)
            else:
                cleanup.callback(chain.desk.stop)
            for core in chain.vms:
                cleanup.callback(core.stop)
            for vm in range(5):
                cleanup.callback(SoakGuardian(vault, vm, attach=True).kill)
            self.watch().stop(30)


def alerts(vault, since=0):
    """Raised alerts per class in the `watch` log from line `since` on, and the log's length."""
    counts = {}
    lines = complete_lines(vault.log)
    insist(since <= len(lines), "the watch log shrank since the last checkpoint")
    for line in lines[since:]:
        row = json.loads(line)
        if row.get("state") == "raised":
            counts[row["class"]] = counts.get(row["class"], 0) + 1
    return counts, len(lines)


def heights(chain):
    named = [("desk", chain.desk), *((f"guardian-{core.vm}", core) for core in chain.vms)]
    return {name: core("getblockcount") for name, core in named}


def probe(soak):
    """What runs and what it reports: guardians, Bitcoin Core, watch, status and alerts."""
    vault, chain = soak.vault, soak.chain
    seen = {"guardians": {}, "backends": {}, "problems": []}
    for node, member in enumerate(vault.members):
        try:
            seen["guardians"][node] = member.alive()
        except (OSError, subprocess.SubprocessError):
            seen["guardians"][node] = False
        if not seen["guardians"][node]:
            seen["problems"].append(f"node {node} on guardian-{member.vm} is not running")
    for name, core in [("desk", chain.desk), *((f"guardian-{core.vm}", core) for core in chain.vms)]:
        try:
            seen["backends"][name] = {"free_mib": core.probe()}
        except (ValueError, OSError, subprocess.SubprocessError) as error:
            seen["backends"][name] = {"down": True}
            seen["problems"].append(str(error).splitlines()[0])
    seen["watch"] = soak.watch().identity() is not None
    if not seen["watch"]:
        seen["problems"].append("watch is not running")
    try:
        result = subprocess.run([str(vault.pilot.operator), "status", "--sealed", str(vault.sealed), "--key",
                                 str(vault.key), "--journal", str(vault.journal)], env={}, cwd=vault.pilot.desk,
                                capture_output=True, timeout=120)
        seen["status_exit"], seen["status"] = result.returncode, result.stdout.decode(errors="replace")
        if not d.all_well(seen["status_exit"], seen["status"], vault.rust_nodes()):
            seen["problems"].append(f"status exited {result.returncode}: {seen['status'].splitlines()[-1:]}")
    except (OSError, subprocess.SubprocessError):
        seen["status_exit"], seen["status"] = None, ""
        seen["problems"].append("the operator status command could not complete")
    # A checkpoint answers for the alerts raised since the one before it.
    seen["alerts"], seen["watch_lines"] = alerts(vault, soak.facts["watch_lines"])
    seen["alerts_total"] = alerts(vault)[0]
    if seen["alerts"]:
        seen["problems"].append(f"watch raised {seen['alerts']} since the last checkpoint")
    return seen


def synced(chain):
    """Every backend at one tip, out of initial block download; their heights."""
    if chain.regtest:
        chain.synced()
    else:
        def same():
            tips = {core("getbestblockhash") for core in chain.daemons}
            return len(tips) == 1 and not any(core("getblockchaininfo")["initialblockdownload"] for core in chain.daemons)
        until(same, 600, "every backend at one signet tip")
    return heights(chain)


def refresh(soak):
    vault, chain, pilot, facts = soak.vault, soak.chain, soak.pilot, soak.facts
    chain.ripen(facts["last_coin"], vault.policy["refresh_min_interval_secs"])
    out = vault.folder / f"refresh-{facts['refreshes'] + 1}"
    planned = vault.op("refresh plan", *chain.desk.flags, "--fee", pilot.refresh_fee, "--out", out)
    txid = planned.split()[1]
    vault.sign(vault.user, out / "refresh.psbt")
    begin_transaction(soak, "refresh", txid)
    vault.op("refresh submit", "--key", vault.key, "--psbt", out / "refresh.psbt", "--journal", vault.journal,
             "--node", facts["refreshes"] % 5)
    vault.released(txid, 120, "the soak's Refresh")
    return finish_transaction(soak)


def spend(soak):
    vault, chain, pilot, facts = soak.vault, soak.chain, soak.pilot, soak.facts
    node = facts["spends"] % 5
    name = f"spend-{facts['spends'] + 1}"
    planned = vault.plan(name, pilot.unit // 20)
    begin_transaction(soak, "spend", planned[1]["hot.psbt"])
    reply, hot, _ = vault.spend(name, pilot.unit // 20, vault.pins[0], node=node, planned=planned)
    insist(reply.startswith(f"node {node} accepted"), f"the soak's Hot spend: {reply}")
    absent = vault.silent(hot, vault.policy["hold_secs"] - 5, "the soak's Hot spend")
    vault.released(hot, 120, "the soak's Hot spend")
    return finish_transaction(soak), absent


def begin_transaction(soak, kind, txid):
    soak.facts["pending"] = {"kind": kind, "txid": txid}
    soak.save()


def finish_transaction(soak):
    pending = soak.facts.pop("pending")
    counter = {"refresh": "refreshes", "spend": "spends"}[pending["kind"]]
    soak.facts[counter] += 1
    soak.facts["last_coin"] = pending["txid"]
    soak.save()
    return pending["txid"]


def report(soak):
    facts, rows = soak.facts, soak.rows()
    ended = facts.get("stopped") or time.time()
    lines = [f"# Survivor soak: {facts['name']}", "",
            f"Network: {facts['network']}. Unit: {facts['unit']} sats. Wallet ID: {facts.get('wallet_id', '')}.",
             f"Sealed {utc(facts['created'])}; {'stopped ' + utc(facts['stopped']) if facts.get('stopped') else 'running'}; "
            f"age {span(ended - facts['created'])}. Guardian VMs {facts.get('vms', [])}, port {facts['port']}.",
             f"Checkpoints: {sum(row['kind'] == 'check' for row in rows)}, of which "
             f"{sum(row['kind'] == 'check' and row['outcome'] != 'ok' for row in rows)} failed. "
             f"Hot spends: {facts['spends']}. Refreshes: {facts['refreshes']}.", "",
             *d.mixed_report(facts).splitlines(),
             "| At (UTC) | Kind | Outcome | Host load | Guardians up | New alerts | Desk height | Spend | Refresh | Detail |",
             "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
    for row in rows:
        up = sum(row.get("guardians", {}).values())
        detail = " ".join(row.get("detail", "").splitlines()).replace("|", "\\|")
        lines.append(f"| {utc(row['at'])} | {row['kind']} | {row['outcome']} | "
                     f"{row.get('load', [''])[0]} | {up} of 5 | "
                     f"{sum(row.get('alerts', {}).values())} | {row.get('heights', {}).get('desk', '')} | "
                     f"{row.get('spend') or ''} | {row.get('refresh') or ''} | {detail} |")
    d.c.write_private(soak.folder / "report.md", "\n".join(lines) + "\n")


def init(args):
    soak = Soak(args.state_dir)
    insist(re.fullmatch(r"[a-z][a-z0-9-]{0,31}", args.name), "--name is lowercase letters, digits and dashes")
    unit = d.UNIT[args.network] if args.unit_sats is None else args.unit_sats
    insist(d.MIN_UNIT <= unit <= d.COIN, f"--unit-sats is {d.MIN_UNIT} to {d.COIN}")
    insist(subprocess.check_output(["stat", "-f", "-c", "%T", "/dev/shm"], text=True).strip() == "tmpfs",
           "the soak needs tmpfs on /dev/shm")
    swaps = Path("/proc/swaps").read_text().splitlines()[1:]
    insist(all(line.split()[0].startswith("/dev/zram") for line in swaps), "the soak needs RAM-backed swap or no swap")
    d.need_rust(args.state_dir, args.rust_members)
    insist(not soak.folder.exists(), f"{soak.folder} exists: keep its record elsewhere and remove it first")
    soak.folder.mkdir(mode=0o700)
    soak.facts = {"network": args.network, "unit": unit, "name": args.name, "port": PORT, "spends": 0,
                  "refreshes": 0, "watch_lines": 0, "stopped": None, "created": int(time.time()), "phase": "initializing"}
    if args.rust_members:
        soak.facts["rust_members"] = args.rust_members
    soak.save()
    soak.ram.mkdir(mode=0o700)
    soak.open()
    pilot, chain = soak.pilot, soak.chain
    try:
        soak.facts.update(pilot.mixed())
        for vm in range(5):
            pilot.prepare(vm)
            pilot.reset(vm)
        chain.start()
        if not chain.regtest:
            need = COINS * (pilot.unit + chain.funding_reserve())
            spendable, _ = chain.balance()
            insist(spendable >= need, f"fund the desk wallet at {chain.address} with {d.sbtc(need - spendable)} more "
                                      f"sBTC; the soak needs {d.sbtc(need)}")
        vault = SoakVault(pilot, chain, args.name, port=PORT)
        soak.facts.update({"vms": vault.vms, "policy": vault.policy, "wallet_id": vault.manifest.get("wallet_id", ""),
                           "desk_rpc": chain.desk.rpc, "miner": chain.address if chain.regtest else None})
        d.c.write_private(soak.secrets, json.dumps({"pins": [pin.decode() for pin in vault.pins],
                                                   "cores": [core.password for core in chain.daemons],
                                                   "inventory": [value.hex() for value in pilot.inventory]}) + "\n")
        soak.facts["funding"] = funding = []
        # Persist the metadata before the first wallet call. Its response can be lost after broadcast.
        soak.save()
        for _ in range(COINS):
            funding.append(vault.fund(pilot.unit))
            soak.save()
        chain.mine()
        vault.start()
        vault.healthy()
        with open(soak.ram / "watch.out", "ab") as out, open(soak.ram / "watch.err", "ab") as err:
            watcher = subprocess.Popen([str(part) for part in (
                pilot.operator, "watch", "--sealed", vault.sealed, "--key", vault.key, "--journal", vault.journal,
                "--log", vault.log, "--on-alert", vault.hook.path)], cwd=soak.folder, env={}, stdin=subprocess.DEVNULL,
                stdout=out, stderr=err, start_new_session=True)
        try:
            pilot.pid_file(WATCH, watcher)
        except OSError:
            watcher.kill()
            watcher.wait()
            raise
        # watch opens its log before its first poll, which takes a few seconds.
        until(lambda: vault.log.exists() or watcher.poll() is not None, 60, "watch to open its log")
        time.sleep(10)
        insist(watcher.poll() is None, "watch exited at start")
        soak.facts.update({"created": int(time.time()),
                           # The newest coin: the funding transaction with the fewest confirmations.
                           "last_coin": min(funding, key=lambda txid: chain("getrawtransaction", txid, True)["confirmations"]),
                           "phase": "running"})
        soak.append({"kind": "init", "at": int(time.time()), "outcome": "ok", "guardians": {n: True for n in range(5)},
                     "heights": heights(chain), "detail": f"funded with {COINS} x {pilot.unit} sats: {', '.join(funding)}"})
        report(soak)
        soak.save()
    except BaseException as error:
        soak.facts["phase"] = "init failed"
        try:
            soak.cleanup()
        except (ValueError, OSError, subprocess.SubprocessError) as cleanup_error:
            error.add_note(f"cleanup incomplete: {cleanup_error}; retry with soak.py stop")
        else:
            # Keep the keys available for an explicit retirement if any funding went out.
            if "funding" not in soak.facts:
                shutil.rmtree(soak.ram)
                soak.facts["stopped"] = int(time.time())
        soak.save()
        raise
    log(f"soak: vault {args.name} serves on guardian VMs {vault.vms}; watch runs; record in {soak.folder}")


def check(args):
    soak = Soak(args.state_dir)
    soak.load()
    insist(not soak.facts.get("stopped"), "the soak was stopped")
    insist(soak.facts.get("phase") == "running", "the soak did not finish initialization")
    row = {"kind": "check", "at": int(time.time()), "load": d.host_load()}
    done = []
    try:
        soak.open(attach=True)
        seen = probe(soak)
        row.update({key: value for key, value in seen.items() if key not in ("status", "problems")})
        insist(not seen["problems"], "; ".join(seen["problems"]))
        row["heights"] = synced(soak.chain)
        resumed = None
        if pending := soak.facts.get("pending"):
            resumed, txid = pending["kind"], pending["txid"]
            insist(soak.chain.confirmed(txid), f"the previous {resumed} {txid} is still unconfirmed")
            row[resumed] = finish_transaction(soak)
            done.append(f"the interrupted {resumed} is mined")
        if args.refresh and resumed != "refresh":
            row["refresh"] = refresh(soak)
            done.append("the Refresh mined")
        if args.spend and resumed != "spend":
            row["spend"], absent = spend(soak)
            done.append(f"the Hot spend {absent} from its acceptance, then mined")
        after = probe(soak)
        row.update({key: value for key, value in after.items() if key not in ("status", "problems")})
        insist(not after["problems"], "; ".join(after["problems"]))
        row["outcome"] = "ok"
        row["detail"] = "; ".join(["five healthy guardians serve, no alert, backends at one tip", *done])
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
        row["outcome"], row["detail"] = "FAILED", str(error)
    soak.append(row)
    soak.facts["watch_lines"] = row.get("watch_lines", soak.facts["watch_lines"])
    soak.save()
    report(soak)
    log(f"soak check: {row['outcome']}: {row['detail']}")
    return 0 if row["outcome"] == "ok" else 1


def status(args):
    soak = Soak(args.state_dir)
    soak.load()
    facts, rows = soak.facts, soak.rows()
    checks = [row for row in rows if row["kind"] == "check"]
    print(f"soak {facts['name']} on {facts['network']}, unit {facts['unit']} sats, sealed {utc(facts['created'])}, "
          f"age {span((facts.get('stopped') or time.time()) - facts['created'])}"
          f"{', stopped ' + utc(facts['stopped']) if facts.get('stopped') else ''}")
    last = f", last {utc(checks[-1]['at'])} {checks[-1]['outcome']}" if checks else ""
    print(f"checkpoints {len(checks)}, failed {sum(row['outcome'] != 'ok' for row in checks)}{last}; "
          f"Hot spends {facts['spends']}, Refreshes {facts['refreshes']}")
    if facts.get("stopped"):
        return 0
    insist(facts.get("phase") == "running", "the soak did not finish initialization")
    soak.open(attach=True)
    seen = probe(soak)
    print("guardians: " + ", ".join(f"node {node} on guardian-{vm} {'up' if seen['guardians'][node] else 'DOWN'}"
                                    for node, vm in enumerate(facts["vms"])))
    print("bitcoind: " + ", ".join(f"{name} {'DOWN' if value.get('down') else str(value['free_mib']) + ' MiB free'}"
                                   for name, value in seen["backends"].items()))
    print(f"watch: {'running' if seen['watch'] else 'DOWN'}; alerts since the last checkpoint: "
          f"{seen['alerts'] or 'none'}; since init: {seen['alerts_total'] or 'none'}")
    for line in seen["status"].splitlines():
        if line.startswith("guardian ") or line.startswith("status:"):
            print(f"  {line}")
    print("soak: ok" if not seen["problems"] else "soak: ATTENTION: " + "; ".join(seen["problems"]))
    return 0 if not seen["problems"] else 1


def secret_scan(soak):
    """The drills' scan of the desk folder, over the soak's: (outcome, what it found)."""
    inventory = soak.inventory
    if not inventory:
        return "NOT SCANNED", "no secret scan: the soak's secrets are not on record"
    try:
        files = d.c.scan_evidence(soak.folder, inventory, excluded=d.SCAN_EXCLUDED)[0]
    except (ValueError, OSError) as error:
        return "FAILED", f"secret scan: {error}"
    return "ok", f"{files} files of the soak hold none of its {len(inventory)} scalars, PINs and credentials"


def stop(args):
    soak = Soak(args.state_dir)
    soak.load()
    insist(not soak.facts.get("stopped"), "the soak was already stopped")
    detail = []
    seen = {}
    try:
        soak.open(attach=True)
        vault, chain = soak.vault, soak.chain
        balance = int(chain("scantxoutset", "start", [vault.manifest["vault_descriptor"]])["total_amount"] * d.COIN)
        vault.op("retire plan", "--balance", balance, "--record", soak.folder / "retire.json")
        detail.append(f"retirement plan for {balance} sats in retire.json")
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
        detail.append(f"no retirement plan: {error}")
    if vault := getattr(soak, "vault", None):
        try:
            seen = alerts(vault)[0]
        except (ValueError, OSError) as error:
            detail.append(f"watch log unreadable: {error}")
    at = int(time.time())
    try:
        for core in soak.chain.vms:
            core.running = True
        soak.cleanup(attached=True)
        outcome, scanned = secret_scan(soak)
        detail.append(scanned)
        shutil.rmtree(soak.ram)
        soak.facts["stopped"] = at
        soak.save()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        outcome = "FAILED"
        detail.append(f"cleanup incomplete: {error}")
    soak.append({"kind": "stop", "at": at, "outcome": outcome, "alerts": seen,
                 "detail": "; ".join(detail)})
    report(soak)
    log(f"soak stop: {outcome}: {'; '.join(detail)}")
    return 0 if outcome == "ok" else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("init", "check", "status", "stop"):
        command = commands.add_parser(name)
        command.add_argument("--state-dir", type=Path, required=True)
        if name == "init":
            command.add_argument("--network", choices=("regtest", "signet"), default="regtest")
            command.add_argument("--unit-sats", type=int)
            command.add_argument("--name", default="survivor")
            command.add_argument("--rust-members", type=d.rust_members, default=(), metavar="VM,...",
                                 help="VMs, 0 to 4, whose guardians run btc-policy-node-rs --v2 (default none)")
        if name == "check":
            command.add_argument("--spend", action="store_true", help="send one Hot spend and wait until it is mined")
            command.add_argument("--refresh", action="store_true", help="send one Refresh and wait until it is mined")
    args = parser.parse_args()
    args.state_dir = args.state_dir.resolve()
    try:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        with d.pilot_lock(args.state_dir):
            code = {"init": init, "check": check, "status": status, "stop": stop}[args.command](args)
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
        print(f"soak {args.command}: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)
    raise SystemExit(code or 0)


if __name__ == "__main__":
    main()
