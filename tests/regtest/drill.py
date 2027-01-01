"""The operator drill: five network-separated guardians, through the installed binaries only.

Runs as PID 1 of the private PID, mount and network namespaces that tests/regtest/drill.sh
creates. hosts.py gives every guardian one network namespace with its own bitcoind, and every
guardian process and every command to it runs in its own mount namespace, where its own folder
is the only one of the run. The harness plays the people: it carries public files between
folders, types the PINs, kills processes and mines.
Every vault operation is a `btc-policy-node`, `btc-policy-operator` or `btc-policy-verify`
command run outside the source checkout.

  A  setup, Hot spend, Refresh, a dead guardian and the failover past it, status as
     guardians die, the refused replacement, quorum loss, then Recovery from the
     cold artifacts with every guardian process dead; the backup check; the retirement plan
  B  a Normal spend frozen with the second PIN, and its below-floor Escape paid for by
     `escape-wallet serve` in one package
  C  a spend entered under the Duress PIN: Lockdown and the standalone Escape
  D  a rotation with one guardian dead: the sweep, the end refused while its Escape waits, and the end after the
     escape wallet spent it on

Two additional setups make a shorter-lock and a reused-key vault for the successor check.
A local fixture checks mainnet refusal without reaching a public network. The one-machine rehearsal of
docs/operator-guide.md then runs as the guide prints it. The drill record lists every step
with its outcome, the failed one included.
"""
import argparse
from contextlib import contextmanager, ExitStack
from decimal import Decimal
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import textwrap
import time

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1]),
                str(Path(__file__).resolve().parents[1] / "node")]
import ceremony as c
import federation as f
import hosts as h
import journey as j
import kit as k
import lifecycle as l
import multihost as m
from ceremony import insist
from journey import COIN, log, until

LOCK = f.LOCK
POLICY = k.POLICY | j.TIMING | {"refresh_min_interval_secs": 60}
WEAK = ("--allow-weak-kdf",)
STEPS = ("setup", "isolation", "mainnet-refusals", "submit-no-delivery", "startup", "status-wallet", "hot-spend",
         "spend-observed", "refresh",
         "failover", "status-one-lost", "restart-refused", "status-no-spare", "quorum-loss",
         "recovery-before-lock", "recovery-one-key", "recovery", "watch-unrequested", "watch-stopped",
         "second-pin-freeze", "escape-package", "duress-freeze", "standalone-escape", "rotation-sweep", "rotation-refused", "backup-verify", "backup-refusals", "retire-plan",
         "successor-refusals", "guide-rehearsal", "rotation-complete", "spend-inconclusive", "secret-scan")


class DeskCore(j.Core):
    """The operator's own Bitcoin Core: RPC on the harness loopback, P2P on the bridge."""

    def __init__(self, root, inventory):
        super().__init__(root, inventory, "core-operator")
        self.p2p = l.port()
        (root / "desk").mkdir(mode=0o700)
        c.write_private(root / "desk" / "core.auth", f"fixture:{self.password}\n")
        self.flags = ["--core", f"{l.HOST}:{self.rpc}", "--core-auth", root / "desk" / "core.auth"]

    def mesh(self, lower):
        self.network = (f"listen=1\ndiscover=0\nbind={h.HARNESS}:{self.p2p}\n" +
                        "".join(f"addnode={peer.host.address}:{peer.p2p}\n" for peer in lower))


class Chain(f.Chain):
    @contextmanager
    def running(self):
        with ExitStack() as cleanup:
            for index, daemon in enumerate(self.daemons):
                daemon.mesh(self.daemons[:index])
            for daemon in self.daemons:
                cleanup.callback(daemon.stop)
                daemon.start()
            self.daemons[0].miner()
            self.address = self.daemons[0].address
            until(lambda: all(len(d("getpeerinfo")) == len(self.daemons) - 1 for d in self.daemons), 60,
                  "the backend peer mesh")
            self.synced()
            yield self


class Drill:
    def __init__(self, root, bindir, net, chain, desk, inventory):
        self.root, self.net, self.chain, self.desk, self.inventory = root, net, chain, desk, inventory
        self.node, self.operator, self.verifier = (
            bindir / name for name in ("btc-policy-node", "btc-policy-operator", "btc-policy-verify"))
        self.cwd = root / "desk"
        self.record = []

    def step(self, name, detail, outcome="ok"):
        self.record.append({"step": len(self.record) + 1, "name": name, "outcome": outcome, "detail": detail,
                            "at": int(time.time())})
        log(f"{name}: {detail}")

    def op(self, *args, stdin=b"", expect=0, prefix=()):
        result = k.run([*prefix, self.operator, *args], stdin, self.cwd, expect)
        return (result.stdout if expect in (0, 3) else result.stderr).decode()

    def isolated(self, folder, command):
        """The command in its own mount namespace, where the run's folder is a fresh tmpfs that
        holds only `folder`, mounted back at its own path. A folder made after the namespace is
        not in it either."""
        mount, kept = shutil.which("mount"), shlex.quote(str(folder))
        script = (f"{mount} --bind {kept} /tmp\n"
                  f"{mount} -t tmpfs -o size=4k,mode=755 tmpfs {shlex.quote(str(self.root))}\n"
                  f"{shutil.which('mkdir')} -p {kept}\n"
                  f"{mount} --move /tmp {kept}\n")
        return [shutil.which("unshare"), "--mount", "--propagation", "private", shutil.which("sh"), "-euc",
                script + 'exec "$@"', "sh", *map(str, command)]


class EscapeWallet:
    """The escape wallet's own machine: its credential, its TLS seed and a Core wallet with the
    escape keys. Its listener is `btc-policy-operator escape-wallet serve`."""

    def __init__(self, drill, name):
        self.folder, self.port, self.core_wallet = drill.root / name, l.port(), name
        made = drill.op("escape-wallet", "init", "--out", self.folder)
        self.credential = (self.folder / "credential.hex").read_text().strip()
        insist(all((self.folder / part).stat().st_mode & 0o777 == 0o600 for part in ("credential.hex", "tls-seed.hex")),
               "the escape wallet's secrets are not owner-only")
        drill.inventory.extend(bytes.fromhex((self.folder / part).read_text().strip())
                               for part in ("credential.hex", "tls-seed.hex"))
        self.public = {"endpoint": f"{h.HARNESS}:{self.port}", "recipient": 1,
                       "tls_pubkey_hex": made.split()[1]}

    def serve(self, drill, sealed):
        child = l.Node([drill.operator, "escape-wallet", "serve", "--sealed", sealed, "--credential",
                        self.folder / "credential.hex", "--tls-seed", self.folder / "tls-seed.hex", *drill.desk.flags,
                        "--wallet", self.core_wallet, "--package-feerate", "5", "--max-child-fee", "100000"], drill.cwd)
        insist(json.loads(child.line())["event"] == "serving", "the escape wallet did not start serving")
        return child


class Vault:
    def __init__(self, drill, name, *, lock=LOCK, wallet=None, recovery=None, network="regtest", flags=WEAK, **more):
        self.drill, self.name, self.folder = drill, name, drill.root / name
        self.folder.mkdir()
        shared = {"credential_hex": wallet.credential} if wallet else {}
        daemons = drill.chain.daemons
        self.kit = k.ceremony(
            self.folder, drill.node, drill.operator, drill.inventory, ports=[l.port() for _ in range(5)],
            backends=[daemon.backend["rpc_addr"] for daemon in daemons[:5]],
            hosts=[host.address for host in drill.net.hosts], network=network, recovery_lock=lock, policy=POLICY,
            escape_operator=wallet and wallet.public, flags=flags,
            secrets_for=lambda index: {"auth": daemons[index].auth} | shared,
            inside=lambda index, folder, command: drill.net.hosts[index].wrap(drill.isolated(folder, command)),
            recovery=recovery, **more)
        self.sealed, self.desk = self.kit.sealed, self.folder / "coordinator"
        # Each key goes to its holder's folder. The coordinator keeps its own auth key.
        self.key = self.desk / "coordinator.key"
        c.write_private(self.key, self.kit.coordinator.hex() + "\n")
        (self.desk / "journal").write_text("")
        self.user = self.holder("signer", self.kit.user)
        self.cold = [self.holder(f"cold-{index}", scalar) for index, scalar in enumerate(self.kit.recovery)]
        self.children = {}

    def holder(self, name, scalar):
        (self.folder / name).mkdir(mode=0o700)
        c.write_private(self.folder / name / "key", scalar.hex() + "\n")
        return self.folder / name / "key"

    def again(self, index):
        """A new guardian process in the folder and on the host of node `index`, as its operator
        would start one after the first is gone: a new key."""
        old = self.kit.guardians[index]
        return old.replacement(old.folder)

    def record_serving(self):
        for index, guardian in enumerate(self.kit.guardians):
            guardian.serving_line()
            self.children[index] = guardian

    def kill(self, *indexes):
        for index in indexes:
            self.children.pop(index).kill()

    def stop(self):
        """Ends the guardians of a vault used only for offline comparisons."""
        for guardian in self.kit.guardians:
            guardian.kill()

    def op(self, words, *args, **named):
        return self.drill.op(*words.split(), "--sealed", self.sealed, *args, **named)

    def status(self, expect, phrase=""):
        """Polls until `status` exits `expect` with `phrase` in its report."""
        seen = []

        def reached():
            result = subprocess.run([self.drill.operator, "status", "--sealed", self.sealed,
                                     "--bearers", self.kit.bearer_file,
                                     "--journal", self.desk / "journal"], env={}, cwd=self.drill.cwd,
                                    capture_output=True, timeout=120)
            seen[:] = [result.stdout.decode()]
            return result.returncode == expect and phrase in seen[0]

        until(reached, 40, f"status to exit {expect} and report {phrase!r}")
        return seen[0]

    def fund(self, amount):
        chain = self.drill.chain
        address = self.op("receive").strip()
        insist([address] == chain("deriveaddresses", self.kit.manifest["vault_descriptor"]), f"another deposit address: {address}")
        return chain("sendtoaddress", address, Decimal(amount) / COIN, wallet="miner")

    def sign(self, key, *paths):
        self.op("test-sign", "--key", key, *(part for path in paths for part in ("--psbt", path)))

    def submit(self, words, *args, journal=None, ttl=540, stdin=b"", expect=0, offline=False):
        """Submits and goes on while the command watches, or returns the text of an expected refusal."""
        command = (*words.split(), "--sealed", self.sealed, "--key", self.key, *self.drill.desk.flags, "--journal",
                   journal or self.desk / "journal", "--watch-grace-secs", 5,
                   *(("--valid-secs", ttl) if words != "freeze" else ()), *args)
        if expect:
            prefix = (shutil.which("unshare"), "--net") if offline else ()
            return self.drill.op(*command, stdin=stdin, expect=expect, prefix=prefix)
        return k.Submission([self.drill.operator, *command], stdin, self.drill.cwd)

    def spend(self, name, amount, pin, node=0, save=False, expect=0, **options):
        """Plan, sign with the user key, submit under `pin`. Returns the submission and both txids, or a refusal alone."""
        out = self.desk / name
        payee, = self.drill.chain("deriveaddresses", self.kit.manifest["hot_allowlist"][0], [0, 0])
        txids = k.planned(self.op("spend plan", *self.drill.desk.flags, "--destination", payee, "--amount", amount,
                                  "--out", out))
        self.sign(self.user, out / "hot.psbt", out / "escape.psbt")
        sent = self.submit("spend submit", "--hot", out / "hot.psbt", "--escape", out / "escape.psbt", "--node", node,
                           *(("--save", out / "signed.json") if save else ()), stdin=b"SPEND\n" + pin + b"\n",
                           expect=expect, **options)
        return sent if expect else (sent, txids["hot.psbt"], txids["escape.psbt"])

    def entries(self, journal="journal"):
        return [json.loads(line) for line in (self.desk / journal).read_text().splitlines()]

    def released(self, txid, seconds, what):
        chain = self.drill.chain
        until(lambda: txid in chain.pool(), seconds, what)
        chain.mine()
        insist(chain.confirmed(txid), f"{what} was not confirmed")


def set_up_vaults(drill, wallet):
    a = Vault(drill, "a", escape_keys=3, escape_form=k.locked_multisig)
    b = Vault(drill, "b", wallet=wallet)
    cv = Vault(drill, "c")
    d = Vault(drill, "d")
    shorter = Vault(drill, "shorter", lock=LOCK - 1)
    reused = Vault(drill, "reused", recovery=a.kit.recovery)
    for vault in (a, b, cv, d, shorter, reused):
        k.run([drill.verifier, "verify", vault.sealed], cwd=drill.cwd)
    for vault in (shorter, reused):
        vault.stop()
    drill.step("setup", "six vaults: the coordinator saw every guardian serving under its setup attempt, and "
               "btc-policy-verify and the independent encoder accepted their sealed sets")
    own = a.kit.guardians[0].folder
    seen = k.run(drill.isolated(own, [shutil.which("find"), drill.root]), cwd=own).stdout.decode().split()
    insist(set(seen) <= {str(drill.root), str(own.parent), str(own)} and str(own) in seen,
           "a guardian's namespace shows another party's files")
    drill.step("isolation", "each guardian keeps only its host values and key in its process")
    pilot = drill.root / "pilot-refusals"
    pilot.mkdir()
    k.refusals(pilot, drill.node, drill.operator, drill.inventory)
    drill.step("mainnet-refusals", "the setup guardian refused a mainnet configuration on the local fixture",
               "refused-as-expected")
    return a, b, cv, d, shorter, reused


def vault_a(drill, a):
    chain, hold = drill.chain, POLICY["hold_secs"]
    unsent = a.spend("spend-0", 30_000_000, a.kit.pins[0], expect=1, offline=True)
    insist("DEFINITE NO DELIVERY: no /sign request byte was written" in unsent and "watching" not in unsent
           and len(a.entries()) == 1, f"a spend that no guardian could receive: {unsent}")
    drill.step("submit-no-delivery", "from a namespace without routes to the guardians, a spend was recorded as DEFINITE NO "
               "DELIVERY, exit 1, with no watch", "refused-as-expected")
    unwritten = a.spend("spend-unwritten", 30_000_000, a.kit.pins[0], journal=a.desk / "missing" / "journal",
                        expect=1)
    insist("nothing was sent: cannot write the journal" in unwritten, f"an unwritable journal: {unwritten}")
    a.record_serving()
    drill.step("startup", "five guardians of vault A serve, each on its own host from its own folder")
    status = a.status(0, "status: ok")
    insist(status.count("descriptor wallet serving") == 5 and "guardians lost 0 of 5" in status and "hot bound:" in status,
           "status did not report five serving guardians on their descriptor wallets and their Hot bound")
    drill.step("status-wallet", "five serving guardians reported their descriptor wallets serving the vault cache "
               "and the federation-wide Hot bound")

    sent, hot, escape = a.spend("spend-1", 30_000_000, a.kit.pins[0])
    insist(sent.reply.startswith("node 0 accepted") and hot not in chain.pool(), f"Hot spend: {sent.reply}")
    entry = a.entries()[1]
    insist(f"commitment_id {entry['commitment_id']}\n" in sent.reply and entry["txids"] == [hot, escape],
           "the record is not of the accepted commitment")
    insist("PENDING NOT SUBMITTED HERE" not in a.status(0, "pending 1"), "status does not know its own commitment")
    a.released(hot, hold + 25, "the Hot spend")
    # A node subordinates a Refresh until its own watch pass has seen the Hot confirmed.
    until(lambda: a.status(0).count("pending 0") == 5, 40, "every guardian to clear the mined Hot")
    drill.step("hot-spend", f"{hot} planned, signed by the user key, accepted, held {hold} s, broadcast and mined; "
               "every guardian cleared it")
    sent.end()
    drill.step("spend-observed", "spend submit went on watching the operator's own Bitcoin Core and exited 0 once its "
               "change output was there")

    chain("setmocktime", int(time.time()) + 600)
    chain.mine(11)
    chain("setmocktime", 0)
    batches = k.planned(a.op("refresh plan", *drill.desk.flags, "--out", a.desk / "refresh-1"))
    (batch, refresh), = batches.items()
    a.sign(a.user, a.desk / "refresh-1" / batch)
    sent = a.submit("refresh submit", "--psbt", a.desk / "refresh-1" / batch, "--node", 2)
    a.released(refresh, hold, "the Refresh")
    sent.end()
    drill.step("refresh", f"{refresh} consolidated the vault's coins with no PIN and no hold; refresh submit saw it "
               "and exited 0")

    a.kill(0)
    sent, hot, _ = a.spend("spend-2", 10_000_000, a.kit.pins[0])
    insist(sent.reply.startswith("node 1 accepted after no answer from [0]"), f"failover reply: {sent.reply}")
    a.released(hot, hold + 25, "the Hot spend after the failover")
    drill.step("failover", f"guardian 0 killed; the same signed request went on to guardian 1; {hot} mined")
    a.status(3, "guardians lost 1 of 5; 1 more can be lost")
    drill.step("status-one-lost", "status exits 3: guardian 0 unreachable, one more can be lost", "attention-reported")

    with a.again(0) as again:
        again.pair(a.kit.coordinator)
        configuration = (a.sealed / "configuration.toml").read_text()
        insist(again.setup.endorse(configuration, expect=422) == {"error": "member"},
               "a replacement guardian endorsed the lost key's configuration")
    drill.step("restart-refused", "a replacement guardian refused the lost key's configuration", "refused-as-expected")
    sent.end()

    a.kill(1)
    a.status(3, "one more loss leaves Recovery as the only exit")
    drill.step("status-no-spare", "two guardians dead: status says one more loss leaves Recovery as the only exit",
               "attention-reported")
    a.kill(2)
    a.status(3, "QUORUM LOST")
    a.kill(3, 4)
    drill.step("quorum-loss", "three guardians dead: status reports QUORUM LOST; then every guardian process is dead",
               "attention-reported")
    recovery(drill, a)



def recovery(drill, a):
    chain = drill.chain
    packet, final = a.desk / "recovery.psbt", a.desk / "recovery.hex"
    plan = ("recover plan", *drill.desk.flags, "--to", chain.address, "--fee", 10000, "--out", packet)
    refused = a.op(*plan, expect=1)
    insist("cannot move yet" in refused and not packet.exists(), f"early Recovery: {refused}")
    drill.step("recovery-before-lock", "recover plan reports when each coin can move and writes nothing before the lock "
               "matures", "refused-as-expected")
    stamp = max(chain("getblockchaininfo")["mediantime"], int(time.time())) + (LOCK & 0xFFFF) * 512 + 60
    chain("setmocktime", stamp)
    chain.mine(11)
    chain("setmocktime", 0)
    planned = a.op(*plan)
    txid = re.search(r"^recovery ([0-9a-f]{64}) ", planned, re.M)[1]
    insist(f"sequence {LOCK}" in planned and "reached at the tip's" in planned, f"recovery plan: {planned}")
    finalize = ("recover finalize", *drill.desk.flags, "--psbt", packet, "--out", final)
    a.sign(a.cold[0], packet)
    refused = a.op(*finalize, expect=1)
    insist("carries 1 valid recovery signature(s); Recovery needs 2" in refused, f"one-key Recovery: {refused}")
    drill.step("recovery-one-key", "recover finalize refuses a Recovery signed by one cold key", "refused-as-expected")
    a.sign(a.cold[2], packet)
    sent = a.op(*finalize, "--broadcast", "yes")
    insist(f"broadcast {txid}" in sent and "reached at the tip's" in sent, f"mature Recovery: {sent}")
    chain.mine()
    insist(chain.confirmed(txid), "Recovery not confirmed")
    drill.step("recovery", f"{txid} confirmed after median time past crossed the lock: the descriptor, the manifest "
               "and two cold signatures, with no guardian process alive")


def reindexed(folder):
    """The index again over the files as they are, as a careless re-copy would write it."""
    index = json.loads((folder / "backup-index.json").read_text())
    index["files"] = {name: c.sha256((folder / name).read_bytes()).hex() for name in index["files"]}
    (folder / "backup-index.json").write_text(json.dumps(index))


def backup(drill, a, b):
    # Each escape key is in a Bitcoin Core wallet of its own, as on three devices in three places.
    for place in range(3):
        k.escape_keys(drill.desk, f"escape-a{place}", *a.kit.destinations[:3], held=(place,), form=k.locked_multisig)

    def device(place):
        signed = drill.desk("walletprocesspsbt", escape.read_text().strip(), True, "ALL", True, False, wallet=f"escape-a{place}")
        insist(not signed["complete"], "one escape key completed the challenge")
        escape.write_text(signed["psbt"] + "\n")

    copy, proof, escape = a.folder / "backup", a.desk / "challenge.psbt", a.desk / "escape-challenge.psbt"
    shutil.copytree(a.sealed, copy)
    generation = a.kit.manifest["manifest_hash"]
    a.op("backup challenge", "--out", proof, "--escape-out", escape)
    a.sign(a.cold[0], proof)
    full = ("--expect-generation", generation, "--cold-proof", proof, "--escape-proof", escape)
    one_key = drill.op("backup", "verify", copy, *full, expect=1)
    a.sign(a.cold[1], proof)
    device(0)
    one_escape_key = drill.op("backup", "verify", copy, *full, expect=1)
    insist("they cannot spend from the escape wallet" in one_escape_key and "Fix:" in one_escape_key, f"escape proof: {one_escape_key}")
    device(2)
    verified = drill.op("backup", "verify", copy, *full)
    insist(verified.endswith("backup: verified\n"), f"backup verify: {verified}")
    insist("INCOMPLETE" in drill.op("backup", "verify", copy, expect=3), "an unchecked backup was called verified")
    drill.step("backup-verify", "the public set, two cold keys and two of the three escape keys, each in a wallet of its own, by "
               "signed challenges verify; one escape key is refused, and without the proofs the check reports INCOMPLETE (exit 3)")

    def broken(name, change, *words, args=full):
        damaged = a.folder / f"backup-{name}"
        shutil.copytree(copy, damaged)
        change(damaged)
        refusal = drill.op("backup", "verify", damaged, *args, expect=1)
        insist(all(word in refusal for word in (*words, "Fix:")), f"backup refusal for {name}: {refusal}")
        shutil.rmtree(damaged)

    def without_network(folder):
        saved = json.loads((folder / "descriptor-backup.json").read_text())
        (folder / "descriptor-backup.json").write_text(json.dumps({"vault_descriptor": saved["vault_descriptor"]}))
        reindexed(folder)

    def retired_member(folder):
        """OPS-23 names the member vault_descriptor; a file that names it descriptor is refused."""
        saved = json.loads((folder / "descriptor-backup.json").read_text())
        insist(set(saved) == {"vault_descriptor", "network"}, f"the sealed descriptor backup's members: {sorted(saved)}")
        (folder / "descriptor-backup.json").write_text(
            json.dumps({"descriptor": saved["vault_descriptor"], "network": saved["network"]}))
        reindexed(folder)

    def other_generation(folder):
        shutil.copyfile(b.sealed / "manifest.json", folder / "manifest.json")
        reindexed(folder)

    def unknown_configuration_file(folder):
        with (folder / "configuration.toml").open("a") as edited:
            edited.write('\n[chain_backend]\nauth = "fixture"\n')
        reindexed(folder)

    insist("1 of the recovery branch's three keys signed" in one_key and "Fix:" in one_key, f"cold proof: {one_key}")
    broken("missing", lambda folder: (folder / "descriptor.txt").unlink(), "descriptor.txt: missing")
    broken("altered", lambda folder: (folder / "wallet-id.txt").write_text("00" * 32 + "\n"), "wallet-id.txt: altered")
    broken("truncated", lambda folder: (folder / "manifest.json").write_bytes(
        (folder / "manifest.json").read_bytes()[:-40]), "manifest.json: altered or truncated")
    broken("mixed", other_generation, "manifest.json:")
    broken("network", without_network, "descriptor-backup.json: it names no network")
    retired = ("descriptor-backup.json: it names the descriptor under the retired member descriptor",
               "OPS-23 requires vault_descriptor")
    broken("retired-member", retired_member, *retired)
    damaged = a.folder / "backup-retired-member"
    shutil.copytree(copy, damaged)
    retired_member(damaged)
    for words in (("recover", "plan", "--to", drill.chain.address, "--fee", 10000, "--out", a.desk / "retired.psbt"),
                  ("recover", "finalize", "--psbt", a.desk / "retired.psbt", "--out", a.desk / "retired.hex")):
        refusal = drill.op(*words[:2], "--sealed", damaged, *drill.desk.flags, *words[2:], expect=1)
        insist(all(word in refusal for word in (*retired, "Fix:")), f"{' '.join(words[:2])} on the retired member: {refusal}")
    insist(not (a.desk / "retired.psbt").exists(), "recover plan wrote a packet from a refused descriptor backup")
    shutil.rmtree(damaged)
    broken("stray", lambda folder: (folder / "notes.txt").write_text("x"), "notes.txt: not part of the sealed set")
    broken("configuration-secret", unknown_configuration_file, "configuration.toml: unknown TOML table")
    broken("other-proof", lambda folder: None, "not an escape challenge of this vault", args=("--escape-proof", proof))
    broken("generation", lambda folder: None, "not the expected", args=("--expect-generation", "00" * 32))
    drill.step("backup-refusals", "refused, naming the file and the fix: a missing, altered or truncated artifact, "
               "two generations mixed, a stray file, no network, the descriptor under descriptor rather than "
               "vault_descriptor (also refused by recover plan and recover finalize), one cold key, one "
               "escape key, a challenge of other keys, another vault's backup", "refused-as-expected")


def retire(drill, a, cv, shorter, reused):
    record = a.desk / "retire-record.json"
    plan = a.op("retire plan", "--balance", 150_000_000, "--successor", cv.sealed, "--record", record)
    written = json.loads(record.read_text())
    insist(all(route in plan for route in ("1. Hot spends within the sealed budget", "2. The Escape", "3. Recovery")) and
           "none of its 15 keys appears in this vault" in plan and
           written["predecessor"]["wallet_id"] == a.kit.manifest["wallet_id"] and
           written["successor"]["wallet_id"] == cv.kit.manifest["wallet_id"] and
           written["routes"] == ["hot-within-budget", "escape-terminal", "recovery-after-timelock"],
           f"retire plan: {plan}")
    insist("exists already" in a.op("retire plan", "--record", record, expect=1), "an audit record was replaced")
    drill.step("retire-plan", "the three routes with their cost, a successor checked against the vault, and an "
               "audit record that is never overwritten")
    insist("is shorter than this vault's" in a.op("retire plan", "--successor", shorter.sealed, expect=1) and
           "a successor reuses no key" in a.op("retire plan", "--successor", reused.sealed, expect=1) and
           "the successor is this vault" in a.op("retire plan", "--successor", a.sealed, expect=1),
           "a successor with a shorter lock or a reused key was accepted")
    drill.step("successor-refusals", "a successor with a shorter timelock, a reused recovery key, or the vault "
               "itself is refused", "refused-as-expected")


def vault_b(drill, b, wallet):
    """The second-PIN freeze, and the Escape it leads to paid for by the escape wallet."""
    chain = drill.chain
    k.escape_keys(drill.desk, wallet.core_wallet, b.kit.destinations[0])
    listener = wallet.serve(drill, b.sealed)
    b.record_serving()
    # The coin is too small for an Escape that pays its own way into a mempool, so the plan makes one for a child.
    # It goes to another journal, as a spend by someone else holding the coordinator key would.
    sent, hot, escape = b.spend("spend-1", 1000, b.kit.pins[0], save=True, journal=b.desk / "other-journal")
    commitment = sent.reply.split("commitment_id ")[1].split()[0]
    watched(drill, b, commitment)
    insist(sent.kill(signal.SIGINT) == -signal.SIGINT, "Ctrl-C did not end the watch")
    entry, = b.entries("other-journal")
    held = b.op("pending", "--key", b.key, "--journal", b.desk / "other-journal")
    insist(entry["commitment_id"] == commitment and entry["txids"] == [hot, escape]
           and f"{commitment}: agreed across all 5\n" in held, f"what a stopped watch left: {entry} {held}")
    foreign = b.op("pending", "--key", b.key, "--journal", b.desk / "journal")
    insist("unrecognized 1: agreed across all 5; UNRECOGNIZED" in foreign and commitment not in foreign,
           f"a commitment that the record lacks: {foreign}")
    drill.step("watch-stopped", "Ctrl-C ended spend submit during its watch after the warning; the record and the saved "
               "request were complete, and pending found the commitment on all five guardians and gave no id of it "
               "against a record that lacks it")
    frozen = b.submit("freeze", "--request", b.desk / "spend-1" / "signed.json", stdin=b"SPEND\n" + b.kit.pins[1] + b"\n")
    insist(sent.reply == frozen.reply and b.entries()[0]["commitment_id"] == commitment,
           f"the freeze answer differs: {frozen.reply!r} after {sent.reply!r}")
    b.status(3, "FROZEN: 5 guardians are locked down")
    drill.step("second-pin-freeze", "the saved pair resubmitted under the second PIN got the Normal answer, and "
               "five guardians locked down; status reports FROZEN", "attention-reported")
    event = {"event": "refused"}
    deadline = time.monotonic() + POLICY["combine_slack_secs"] + 20
    try:
        while event["event"] != "package":
            event = json.loads(listener.line(max(1, deadline - time.monotonic())))
    except ValueError as error:
        raise ValueError(f"no Escape package: {error}; last event {event}; Escape in a mempool: "
                         f"{escape in chain.pool()}; {b.status(3)}")
    listener.kill()
    insist(event["parent"] == escape and {escape, event["child"]} <= drill.desk.pool() and hot not in chain.pool(),
           "the Escape package is not in the escape wallet's mempool")
    # Peers keep their relay floor for the parent, so the package is mined where it was submitted.
    block, = drill.desk("generatetoaddress", 1, chain.address)
    until(lambda: all(daemon("getbestblockhash") == block for daemon in chain.daemons), 60,
          "the escape wallet's block on every backend")
    insist(chain.confirmed(escape) and chain.confirmed(event["child"]), "the Escape package was not confirmed")
    frozen.kill()
    b.kill(*range(5))
    drill.step("escape-package", f"the below-floor Escape {escape} went to escape-wallet serve over TLS; its child "
               f"{event['child']} paid for both in one submitpackage; mined; the frozen Hot never left")


def watched(drill, b, commitment):
    """`watch` raises the commitment the journal lacks inside its Hold and runs the hook."""
    hook = b.desk / "hook.sh"
    hook.write_text(f"#!/bin/sh\nprintf '%s\\n' \"$1\" >> {b.desk}/hook.calls\n")
    hook.chmod(0o700)
    log_file = b.desk / "watch.jsonl"
    started = time.monotonic()
    b.op("watch", "--key", b.key, "--journal", b.desk / "journal", "--once", "--log", log_file, "--on-alert", hook,
         expect=3)
    lines = [json.loads(line) for line in log_file.read_text().splitlines()]
    raised = [(line["class"], line["key"]) for line in lines if line["state"] == "raised"]
    keys = [f"guardian {index}" for index in range(5)]
    insist(raised and all(kind == "UNREQUESTED_PENDING_COMMITMENT" and key in keys for kind, key in raised) and
           (b.desk / "hook.calls").read_text() == "UNREQUESTED_PENDING_COMMITMENT\n" * len(raised) and
           commitment not in log_file.read_text(),
           f"watch did not raise the unrequested commitment alone: {lines}")
    insist(time.monotonic() - started < POLICY["hold_secs"], "watch took longer than the Hold")
    drill.step("watch-unrequested", f"a spend entered through another journal: watch raised UNREQUESTED_PENDING_COMMITMENT "
               f"for {commitment[:16]} and ran the alert program, inside the Hold", "attention-reported")


def vault_c(drill, cv):
    """A spend entered under the Duress PIN: the same answer, Lockdown, and the Escape alone."""
    chain = drill.chain
    cv.record_serving()
    sent, hot, escape = cv.spend("spend-1", 10_000_000, cv.kit.pins[1], node=3, ttl=120)
    insist(sent.reply.startswith("node 3 accepted"), "Duress spend answer")
    cv.status(3, "FROZEN: 5 guardians are locked down")
    drill.step("duress-freeze", "a spend under the Duress PIN was accepted like any other; five guardians locked down",
               "attention-reported")
    cv.released(escape, POLICY["duress_delay_secs"] + POLICY["combine_slack_secs"] + 5, "the standalone Escape")
    insist(hot not in chain.pool(), "the Duress Hot left the federation")
    cv.kill(*range(5))
    drill.step("standalone-escape", f"the Escape {escape} was broadcast by the guardians and mined; the Hot never left")
    return sent


def rotation(drill, d):
    """`OPS-59`: the sweep of a vault with one dead guardian. Yields before its Escape is spent on."""
    chain, record, out = drill.chain, d.desk / "rotation.jsonl", d.desk / "sweep"
    k.escape_keys(drill.desk, "escape-d", d.kit.destinations[0])
    d.record_serving()
    d.kill(4)
    planned = d.op("rotate plan", *drill.desk.flags, "--trigger", "compromise", "--record", record, "--sweep", out)
    insist("First the sweep, then the next vault." in planned and "150000000 sat in 2 coin(s)" in planned, f"rotate plan: {planned}")
    d.sign(d.user, out / "hot.psbt", out / "escape.psbt")
    sent = d.submit("rotate sweep", "--record", record, "--hot", out / "hot.psbt", "--escape", out / "escape.psbt",
                    stdin=b"SPEND\n" + d.kit.pins[1] + b"\n")
    d.status(3, "4 guardians are locked down")
    d.op("watch", "--key", d.key, "--journal", d.desk / "journal", "--once", expect=3)
    kept = d.desk / f"journal.{d.kit.manifest['manifest_hash'][:16]}.watch"
    row = json.loads(record.read_text().splitlines()[-1])
    insist(kept.exists() and row["step"] == "sweep" and len(row["coins"]) == 2, f"the watch's file and the record: {row}")
    escape = row["escape_txid"]
    drill.step("rotation-sweep", f"guardian 4 dead: rotate plan composed a sweep of both coins, and rotate sweep sent it under "
               f"the second PIN with {escape} in the audit record; four guardians locked down")
    until(lambda: escape in chain.pool(), POLICY["duress_delay_secs"] + POLICY["combine_slack_secs"] + 5, "the Escape of the sweep")
    complete = ("rotate complete", *drill.desk.flags, "--record", record, "--journal", d.desk / "journal")
    refused = d.op(*complete, expect=1)
    insist("2 coin(s) of the last sweep are not spent on the confirmed chain" in refused and kept.exists(),
           f"a rotation ended in the mempool: {refused}")
    chain.mine()
    d.kill(*range(4))
    drill.step("rotation-refused", "rotate complete refused while the Escape waited in the mempool, and deleted nothing",
               "refused-as-expected")
    next_ = yield
    insist("to the sealed escape wallet" in sent.end(), "rotate sweep did not see its Escape")
    drill.desk("sendall", [chain.address], wallet="escape-d")
    until(lambda: chain.pool(), 60, "the escape wallet's own payment")
    chain.mine()
    insist(drill.desk("gettxout", escape, 0) is None, "the escape wallet did not spend the Escape on")
    ended = d.op(*complete, "--successor", next_.sealed)
    last = json.loads(record.read_text().splitlines()[-1])
    insist(f"Its Escape {escape} is confirmed" in ended and "The rotation is in the record." in ended and not kept.exists() and
           last["escape_txid"] == escape and last["successor"]["wallet_id"] == next_.kit.manifest["wallet_id"] and
           "confirmed-chain total, not available-to-spend value: 0 coin(s)" in d.op("balance", *drill.desk.flags),
           f"rotate complete: {ended}")
    drill.step("rotation-complete", f"the escape wallet had spent {escape} on; rotate complete found it in its block, checked the "
               "next vault and deleted what the watch had kept")
    yield


GUIDE = Path(__file__).resolve().parents[2] / "docs/operator-guide.md"
REHEARSAL = ("Vault ready", "serving point reached", "descriptor wallet serving", "status: ok", "node 0 accepted",
             "pending 1", "exit 0", "observed: ", "0.30000000", "QUORUM LOST", "cannot move yet",
             "Recovery needs 2", "exit 1", "broadcast ", "0.69989719", "backup: verified",
             "audit record written to desk/retire-record.json", "Bitcoin Core stopping")


def guide_commands(blocks):
    work, core, keys, guardian, setup, verify, status, spend, down, recover, backup, stop = blocks
    guardian = guardian.strip().replace("127.0.0.1:18500", '127.0.0.1:$((BASE + index))')
    start_guardians = r"""
workers=()
stop_guardians() {
    if (( ${#workers[@]} )); then
        kill "${workers[@]}" 2>/dev/null
        wait "${workers[@]}" 2>/dev/null
        workers=()
    fi
}
trap 'stop_guardians; if declare -F cli >/dev/null; then cli stop >/dev/null 2>&1; fi' EXIT
codes=()
readers=()
for ((index=0; index<5; index++)); do
    exec {reader}< <(exec GUARDIAN_COMMAND)
    workers+=("$!")
    readers+=("$reader")
    IFS= read -r -t 45 -u "$reader" code || exit 1
    codes+=("$code")
done
""".replace("GUARDIAN_COMMAND", guardian)
    setup_input = r"""
{
    printf '%s\n' regtest false "$(pub keys/user.pub)"
    printf '["%s","%s","%s"]\n' "$(pub keys/cold-0.pub)" "$(pub keys/cold-1.pub)" "$(pub keys/cold-2.pub)"
    printf '%s\n' 4194305 "$ESCAPE"
    printf '["%s"]\n' "$HOT"
    printf '%s\n' 1048576 50000000 100000000 172800 8 1 95 1 2592000 100
    printf '%s\n' 15 600 30 5 60 60 '{}' null false 5
    printf '%s\n' "${codes[@]}" yes yes 'correct horse' 'correct horse' 'second rehearsal pin' 'second rehearsal pin'
} | SETUP_COMMAND || exit 1
unset code codes
for reader in "${readers[@]}"; do
    while IFS= read -r -t 15 -u "$reader" line; do
        if [[ "$line" == 'serving point reached' ]]; then
            printf '%s\n' "$line"
            break
        fi
    done
    [[ "$line" == 'serving point reached' ]] || exit 1
done
""".replace("SETUP_COMMAND", setup.strip())
    wait_for_wallets = """
for _ in $(seq 1 45); do
    report=$(btc-policy-operator status --sealed "$S" --journal desk/journal 2>/dev/null)
    if [[ $(grep -c 'descriptor wallet serving' <<< "$report") == 5 ]]; then break; fi
    sleep 1
done
"""
    status = status.replace('btc-policy-operator status', wait_for_wallets + 'btc-policy-operator status', 1)
    return "".join((work, core, keys, start_guardians, setup_input, verify, status, spend, "\nstop_guardians\n",
                    down, recover, backup, stop))


def guide_rehearsal(drill):
    """The guide's commands, with its human input supplied through pipes on regtest."""
    section = GUIDE.read_text(encoding="utf-8").split("\n## 13. Rehearsal on one machine\n")[1]
    blocks = re.findall(r"^ *```sh\n(.*?)^ *```$", section, re.S | re.M)[1:]
    insist(len(blocks) == 12, f"the guide's rehearsal has {len(blocks)} command blocks, expected 12")
    insist(shutil.which("jq"), "jq is required for the guide rehearsal")
    path = f"{drill.operator.parent}:{os.environ['PATH']}"
    script = guide_commands(list(map(textwrap.dedent, blocks)))
    done = subprocess.run(["bash", "-s"], input=script.encode(), env={"PATH": path}, cwd="/",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=420)
    output, at = done.stdout.decode(errors="replace"), 0
    for phrase in REHEARSAL:
        found = output.find(phrase, at)
        insist(found >= 0, f"the guide's rehearsal did not reach {phrase!r}: {output[at:][-900:]}")
        at = found + len(phrase)
    insist(done.returncode == 0, f"the guide exited {done.returncode}")
    drill.step("guide-rehearsal", "section 13 ran through setup and a Hot spend, then lost its quorum; "
               "Recovery was refused twice, later confirmed, and the backup was verified")


def write_record(drill, path):
    """OPS-63: the record is on disk before the run ends, and reads back as it was written."""
    text = json.dumps({"drill": "operator-kit", "steps": drill.record}, indent=1) + "\n"
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)
        handle.flush()
        os.fsync(handle.fileno())
    insist(Path(path).read_text(encoding="utf-8") == text, "the drill record does not read back")


def drill(bindir, record_path):
    inventory = []
    with c.ram_folder("policy-drill-") as root, l.stopping_guardians(), ExitStack() as stack:
        net = h.Net()
        desk = DeskCore(root, inventory)
        chain = Chain([*(m.Daemon(root, inventory, host) for host in net.hosts), desk])
        run = Drill(root, bindir, net, chain, desk, inventory)
        try:
            stack.enter_context(chain.running())
            wallet = EscapeWallet(run, "escape-b")
            a, b, cv, d, shorter, reused = set_up_vaults(run, wallet)
            # Every deposit is mined before the first mock-time jump: Bitcoin Core schedules its
            # transaction announcements on the mocked clock, so the miner relays nothing for a
            # while after a jump is undone.
            for vault, amount in ((a, COIN), (a, COIN // 2), (b, k.SMALL * desk.rate()), (cv, COIN),
                                  (d, COIN), (d, COIN // 2)):
                vault.fund(amount)
            chain.mine()
            vault_a(run, a)
            vault_b(run, b, wallet)
            frozen = vault_c(run, cv)
            moved = rotation(run, d)
            next(moved)
            backup(run, a, b)
            retire(run, a, cv, shorter, reused)
            guide_rehearsal(run)
            moved.send(reused)
            insist("inconclusive: " in frozen.end(observed=False), "the watch of a Hot that never left")
            run.step("spend-inconclusive", "the submission whose Hot never left ended its watch with exit 1, the "
                     "inconclusive report and the warning not to reissue", "attention-reported")
            files = 0
            for vault in (a, b, cv, d, shorter, reused):
                # Everything the coordinator side wrote, against every secret but its own auth key.
                files += c.scan_evidence(vault.desk, [item for item in inventory if item != vault.kit.coordinator])[0]
            staged = root / "record"
            staged.mkdir()
            run.step("secret-scan", f"{files} coordinator files and the drill record hold none of the "
                     f"{len(inventory)} scalars, PINs and credentials of the run")
            write_record(run, staged / "record.json")
            c.scan_evidence(staged, inventory)
        except (ValueError, OSError, KeyError, IndexError) as error:
            run.step("failure", str(error), "FAILED")
            write_record(run, record_path)
            raise ValueError(f"{error} (after {len(run.record) - 1} recorded steps)")
        insist(tuple(row["name"] for row in run.record) == STEPS and all(row["outcome"] != "FAILED" for row in run.record),
               "the drill record does not list every step")
        write_record(run, record_path)
    log(f"drill: PASS, {len(STEPS)} steps recorded in {record_path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bindir", type=Path, help="directory holding the built binaries")
    parser.add_argument("record", type=Path, help="where the drill record is written")
    args = parser.parse_args()
    insist(os.getpid() == 1, "the drill requires its own PID namespace")
    try:
        drill(j.install_binaries(args.bindir), args.record)
    except (ValueError, OSError) as error:
        print(f"drill: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
