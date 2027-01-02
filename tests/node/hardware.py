"""Hardware-signer setup, wallet policy artifacts and derivation fields for published vaults."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hmac
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import struct
import subprocess
import sys
import time
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
from ceremony import insist
import journey as j
import lifecycle as l
import kit as k
import setup_wire as setup
from contextlib import ExitStack

ROOT = Path(__file__).resolve().parents[2]
VAULTS = json.loads((ROOT / "tests/vectors/protocol-vectors.json").read_text())["wallet_policy"]
POLICY = "wallet-policy.json"
VERSIONS = {"bitcoin": 0x0488B21E, "signet": 0x043587CF, "regtest": 0x043587CF}
HARD = 1 << 31


class Account:
    """The extended key at `path` below a seed, computed from the secrets: BIP-32's private side."""

    def __init__(self, seed, path, network="signet", secret=None):
        digest = hmac.digest(b"Bitcoin seed", seed, "sha512")
        self.secret, self.chain, self.path = digest[:32], digest[32:], path
        self.network, self.parent, self.number = network, bytes(4), 0
        self.fingerprint = c.hash160(c.public(self.secret))[:4].hex()
        self.steps = [int(part.rstrip("'")) + HARD * part.endswith("'") for part in path.split("/") if part]
        for step in self.steps:
            self.descend(step)

    def descend(self, step):
        self.parent, self.number = c.hash160(c.public(self.secret))[:4], step
        if step < HARD:
            self.secret, self.chain = c.child(self.secret, self.chain, step)
        else:
            digest = hmac.digest(self.chain, b"\0" + self.secret + step.to_bytes(4, "big"), "sha512")
            scalar = (int.from_bytes(digest[:32], "big") + int.from_bytes(self.secret, "big")) % c.ORDER
            self.secret, self.chain = scalar.to_bytes(32, "big"), digest[32:]

    def key(self, version=None, depth=None, number=None):
        head = struct.pack(">IB", version or VERSIONS[self.network], len(self.steps) if depth is None else depth)
        return c.base58check(head + self.parent + (self.number if number is None else number).to_bytes(4, "big") +
                             self.chain + c.public(self.secret))

    def private(self):
        head = struct.pack(">IB", 0x04358394 if self.network != "bitcoin" else 0x0488ADE4, len(self.steps))
        return c.base58check(head + self.parent + self.number.to_bytes(4, "big") + self.chain + b"\0" + self.secret)

    def text(self, fingerprint=None, path=None, **changed):
        """`path` is the origin's text after the fingerprint, with its first slash."""
        return f"[{fingerprint or self.fingerprint}{'/' + self.path if path is None else path}]{self.key(**changed)}"

    @property
    def definite(self):
        """The secret of the `/0/0` child."""
        middle, chain = c.child(self.secret, self.chain, 0)
        return c.child(middle, chain, 0)[0]

    @property
    def derivation(self):
        """`OPR-94`: the value of this key's derivation field."""
        return bytes.fromhex(self.fingerprint) + struct.pack(f"<{len(self.steps) + 2}I", *self.steps, 0, 0)


def seed(name):
    return c.sha256(b"hardware fixture " + name.encode())


def people(vault):
    """The user's account, the three recovery accounts and the guardians of a published vault."""
    make = lambda row: Account(bytes.fromhex(row["seed"]), row["path"], vault["network"])
    return (make(vault["user"]), [make(row) for row in vault["recovery"]],
            [c.HeldKey(bytes.fromhex(row["parent_secret"])) for row in vault["guardians"]])


def hints(*rows):
    """`OPR-94`: the published derivation value of each definite key."""
    return {bytes.fromhex(row["pubkey"]): bytes.fromhex(row["derivation"]) for row in rows}


class Desk:
    """The operator and the verifier over folders of one published vault."""

    def __init__(self, root, operator, verifier, vault):
        self.root, self.operator, self.verifier, self.vault = root, operator, verifier, vault
        self.network, self.count = vault["network"], 0
        self.user, self.recovery, self.guardians = people(vault)
        path = f"84'/{0 if self.network == 'bitcoin' else 1}'/0'"
        self.escape, self.hot = (Account(seed(name), path, self.network) for name in ("escape", "hot"))
        self.beside = [Account(seed(name), path, self.network) for name in ("escape 1", "escape 2")]
        self.coordinator = c.public(seed("coordinator")).hex()
        self.sealed = None

    def escaping(self, text):
        """The escape wallet of one key, or on mainnet a wallet that `MAN-51` admits with this key in it."""
        keys = [text, *(account.text() for account in self.beside)]
        return k.locked_multisig([f"{key}/*" for key in keys]) if self.network == "bitcoin" else c.checksum(f"wpkh({text}/*)")

    def spec(self, option=True):
        """The ceremony input, with the option or with the same keys in definite form."""
        single = lambda account: c.checksum(f"wpkh({account.text()}/*)")
        policy = {name: value for name, value in c.FIXTURES.items() if name != "network" and name != "protocol_version"}
        spec = {"network": self.network, "recovery_timelock": self.vault["recovery_timelock"],
                "coordinator_auth_pubkey": self.coordinator, "escape_descriptor": self.escaping(self.escape.text()),
                "hot_allowlist": [single(self.hot)],
                "policy": policy | {"max_derivation_index": 20, "max_msg_bytes": c.MAX_MSG_BYTES},
                "guardians": [{"signing_pubkey": held.signing_pubkey, "channel_pubkey": held.channel_pubkey,
                               "parent_pubkey": held.parent_pubkey}
                              for index, held in enumerate(self.guardians)]}
        if option:
            return spec | {"wallet_policy": True, "user_xpub": self.user.text(),
                           "recovery_xpubs": [account.text() for account in self.recovery]}
        return spec | {"user_pubkey": c.public(self.user.definite).hex(),
                       "recovery_pubkeys": [c.public(account.definite).hex() for account in self.recovery]}

    def run(self, *args, typed="", largest=None):
        """`largest` is the size of a file at which a write fails."""
        capped = lambda: (signal.signal(signal.SIGXFSZ, signal.SIG_IGN), resource.setrlimit(resource.RLIMIT_FSIZE, (largest, largest)))
        return subprocess.run([str(part) for part in args], cwd=self.root, env={}, input=typed, capture_output=True,
                              text=True, timeout=60, restore_signals=False, preexec_fn=largest and capped)

    def fresh(self):
        self.count += 1
        return self.root / f"case-{self.count}"

    def setup(self, spec, typed="yes\n"):
        output = self.fresh()
        candidates = (seed("coordinator"), seed("next coordinator"), self.user.secret,
                      *(bytes.fromhex(row["parent_secret"]) for row in self.vault["guardians"]))
        coordinator = next(scalar for scalar in candidates
                           if c.public(scalar).hex() == spec["coordinator_auth_pubkey"])
        key_file = self.root / "setup.key"
        if key_file.exists():
            key_file.unlink()
        c.write_private(key_file, coordinator.hex() + "\n")
        with ExitStack() as stack:
            peers = []
            for member, row in zip(self.guardians, spec["guardians"], strict=True):
                def bundle(peer, route, body, row=row):
                    return (200, row) if route == "pair" else NotImplemented
                peers.append(stack.enter_context(setup.Stub(member, change=bundle)))
            given = spec | {"guardians": [peer.code for peer in peers]}
            if typed.endswith("\n") and typed not in ("\n",) and typed.strip() == typed[:-1]:
                typed += "yes\n190725\n190725\n837516\n837516\n"
            made = k.setup_run(self.operator, self.root, key_file, output, given, typed.encode())
            self.paired = any(peer.calls for peer in peers)
        made.stdout, made.stderr = made.stdout.decode(), made.stderr.decode()
        return output, made

    def make(self, spec):
        lock = spec["recovery_timelock"]
        seconds = (lock - (1 << 22)) * 512
        days = seconds * 100 // 86400
        answer = ("yes" if self.network != "bitcoin" or lock >= c.RECOVERY_LOCK else
                  f"{seconds} seconds" if seconds < 86400 else f"{days // 100}.{days % 100:02} days")
        folder, made = self.setup(spec, f"{answer}\n")
        insist(made.returncode == 0, f"setup refused: {made.stderr}")
        return folder, made.stdout.replace(str(folder), "FOLDER")

    def edited(self, edit):
        """A copy of the sealed set with `wallet-policy.json` changed and its index entry refreshed."""
        copy = self.fresh()
        shutil.copytree(self.sealed, copy)
        path = copy / POLICY
        path.write_text(edit(path.read_text()))
        self.reindex(copy, {POLICY: c.sha256(path.read_bytes()).hex()})
        return copy

    @staticmethod
    def reindex(copy, changed):
        index = json.loads((copy / "backup-index.json").read_text())
        index["files"] = {name: digest for name, digest in (index["files"] | changed).items() if digest}
        (copy / "backup-index.json").write_text(json.dumps(index))


def name(vault):
    return f"{vault['threshold']}-of-{len(vault['guardians'])}"


def published(desk):
    """WIR-44 and CNF-186: the published file, and nothing else changed by the option."""
    vault = desk.vault
    rows = [vault["user"], *vault["recovery"]]
    for account, row in zip([desk.user, *desk.recovery], rows, strict=True):
        insist((account.text(), c.public(account.definite).hex(), account.derivation.hex()) ==
               (row["xpub"], row["pubkey"], row["derivation"]), "the harness derives another published account")
    folder, _ = desk.make(desk.spec())
    desk.sealed = sealed = folder / "sealed"
    manifest = json.loads((sealed / "manifest.json").read_text())
    insist((sealed / POLICY).read_bytes() == vault["wallet_policy_json"].encode(),
           "the ceremony sealed another wallet policy file than the published one")
    insist((manifest["vault_descriptor"], manifest["wallet_id"]) == (vault["vault_descriptor"], vault["wallet_id"]),
           "the ceremony sealed another descriptor or wallet_id than the published ones")
    insist(not (folder / POLICY).exists(), "the assembly wrote a copy of the wallet policy file")
    plain, _ = desk.make(desk.spec(option=False))
    for name in ("descriptor.txt", "wallet-id.txt", "coordinator-auth.pubkey", "descriptor-backup.json"):
        insist((plain / "sealed" / name).read_bytes() == (sealed / name).read_bytes(), f"the option changed {name}")
    insist({path.name for path in sealed.iterdir()} == {path.name for path in plain.glob("sealed/*")} | {POLICY},
           "the option added another file than the wallet policy")
    says(desk.run(desk.verifier, "verify", sealed), 0, vault["wallet_id"], "offline verification")
    says(desk.run(desk.operator, "backup", "verify", sealed), 3, "ok: wallet-policy.json is this vault's wallet policy",
         "backup verify with the file")
    says(desk.run(desk.operator, "backup", "verify", plain / "sealed"), 3, "no wallet policy file: this set has no wallet-policy.json",
         "backup verify without the file")


def says(result, code, needle, what):
    insist(result.returncode == code and needle in (result.stderr if code in (1, 2) else result.stdout),
           f"{what}: exit {result.returncode}, {(result.stdout + result.stderr)[-400:]!r}")


def short_hold(desk):
    """`MAN-29`: on each network a Hold below the duress delay is asked about before the pairing, and taken."""
    spec = desk.spec(option=False)
    spec["policy"] |= {"hold_secs": 120, "epsilon_secs": 60, "duress_delay_secs": 21600,
                       "max_commitment_age_secs": 40000}
    for typed, code in (("yes\nno\n", 1), ("yes\nyes\n", 0)):
        _, made = desk.setup(spec, typed)
        insist((made.returncode, desk.paired) == (code, not code) and "What remains of it is 0 h 01 min 00 s." in made.stderr,
               f"a Hold below the duress delay on {desk.network}, answered {typed!r}: exit {made.returncode}: {made.stderr[-400:]}")


def confirmed(desk):
    """CNF-114, OPR-78 and OPR-79: the one question, the only line that confirms it, and the record of a short
    lock on mainnet."""
    mainnet, record = desk.network == "bitcoin", "timelock-confirmation.txt"
    for units, days, value in ((30375, "180.00 days", None), (30374, "179.99 days", "179.99 days"),
                               (169, "1.00 days", "1.00 days"), (168, "0.99 days", "86016 seconds")):
        spec, lock = desk.spec(option=False) | {"recovery_timelock": 1 << 22 | units}, f"{days} ({units} units of 512 seconds)"
        answer = value if mainnet and value else "yes"
        fixed = [] if answer == "yes" else ["yes\n", f"{units}\n", f"{1 << 22 | units}\n"]
        for typed in ("", answer, "\n", f"{answer} \n", f"{answer.upper()}\n", *fixed):
            out, made = desk.setup(spec, typed)
            insist(made.returncode == 1 and not out.exists(), f"the assembly of a lock of {days} was written after {typed!r}")
            insist(not desk.paired, "a guardian was paired before the timelock confirmation")
            says(made, 1, "was not confirmed: nothing was written", f"a lock of {days} answered {typed!r}")
        before = int(time.time())
        out, made = desk.setup(spec, f"{answer}\n")
        insist(made.returncode == 0, f"a lock of {days} confirmed with {answer!r} was refused")
        due = [time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime(at + units * 512)) for at in (before, int(time.time()))]
        shown = [f"recovery timelock: {lock}, raw value {1 << 22 | units}\nearliest maturity for coins confirmed now: {at}\n"
                 for at in due]
        insist(any(text in made.stderr for text in shown) and f"Type {answer} to confirm:\n" in made.stderr and
               ("below the default of 180.00 days" in made.stderr) == (value is not None),
               f"the question about a lock of {days} lacks a form, its maturity or its warning: {made.stderr!r}")
        kept = (out / "record" / record).read_text() if (out / "record" / record).exists() else None
        insist(kept is None if answer == "yes" else f"typed: {answer}\n" in kept and any(text in kept for text in shown),
               f"the assembly folder's record of a lock of {days}: {kept!r}")


def refused(desk):
    """CNF-186: an option that is half given, or a key that MAN-47 does not admit."""
    spec, plain = desk.spec(), desk.spec(option=False)
    user, cold = desk.user, desk.recovery[1]
    without = lambda source, *names: {name: value for name, value in source.items() if name not in names}
    other = "signet" if desk.network == "bitcoin" else "bitcoin"
    first = lambda **changed: spec | {"guardians": [spec["guardians"][0] | changed, *spec["guardians"][1:]]}
    keyed = lambda text: spec | {"user_xpub": text}
    chilled = lambda text: spec | {"recovery_xpubs": [spec["recovery_xpubs"][0], text, spec["recovery_xpubs"][2]]}
    soft, last = Account(seed("soft"), "48'/1'/7", desk.network), user.steps[-1]
    foreign = Account(bytes.fromhex(desk.vault["user"]["seed"]), user.path, other)
    not_key = "not an extended public key with its origin and nothing after it"
    cases = [
        ("another parent", first(parent_pubkey=desk.guardians[1].parent_pubkey), "gave an unrecognized pairing reply"),
        ("the signing key as parent", first(parent_pubkey=desk.guardians[0].signing_pubkey), "gave an unrecognized pairing reply"),
        ("a parent off the curve", first(parent_pubkey="02" + "ff" * 32), "gave an unrecognized pairing reply"),
        ("one guardian without a parent", spec | {"guardians": [without(spec["guardians"][0], "parent_pubkey"),
                                                              *spec["guardians"][1:]]}, "gave an unrecognized pairing reply"),
        ("no user_xpub", without(spec, "user_xpub"), "missing text member user_xpub"),
        ("no recovery_xpubs", without(spec, "recovery_xpubs"), "missing array member recovery_xpubs"),
        ("two recovery_xpubs", spec | {"recovery_xpubs": spec["recovery_xpubs"][:2]}, "recovery-multisig"),
        ("user_pubkey beside it", spec | {"user_pubkey": plain["user_pubkey"]}, "user_pubkey is refused beside wallet_policy true"),
        ("recovery_pubkeys beside it", spec | {"recovery_pubkeys": plain["recovery_pubkeys"]},
         "recovery_pubkeys is refused beside wallet_policy true"),
        ("a flag that is text", spec | {"wallet_policy": "true"}, "wallet_policy must be true or false")]
    if desk.network == "bitcoin":
        operator = {"endpoint": "127.0.0.1:9100", "recipient": 7}
        cases.append(("an escape operator on mainnet", spec | {"escape_operator": operator}, "escape operator is for test networks only"))
    for flag in ({}, {"wallet_policy": False}):
        cases += [(f"{name} with {flag or 'no wallet_policy'}", plain | flag | {name: spec[name]},
                   f"{name} is refused without wallet_policy true") for name in ("user_xpub", "recovery_xpubs")]
    for where, name, put in ((user, "user_xpub", keyed), (cold, "recovery_xpubs[1]", chilled)):
        text = where.text()
        hidden = where.private()
        cases += [(f"a private key in {member}", spec | {member: given}, f"refused: {shown}") for member, given, shown in (
            ("escape_descriptor", f"wpkh({hidden}/0/*)#aaaaaaaa", "escape_descriptor: the descriptor does not parse\n"),
            ("hot_allowlist", [hidden], "hot_allowlist[0]: the descriptor does not parse\n"),
            ("guardians", [spec["guardians"][0] | {"signing_pubkey": hidden}, *spec["guardians"][1:]],
             "guardian 0 gave an unrecognized pairing reply"))]
        cases += [(f"{name}: {what}", put(changed), f"refused: {name}: {reason}\n") for what, changed, reason in (
            ("a private key", text.split("]")[0] + "]" + where.private(), not_key),
            ("another network", foreign.text(), "it is an extended key of another network"),
            ("neither version", where.text(version=0x045F1CF6), not_key),
            ("a bad checksum", text[:-1] + ("2" if text[-1] != "2" else "3"), not_key),
            ("no origin", where.key(), "its origin needs a master fingerprint and at least one path component"),
            ("no path", where.text(path=""), "its origin needs a master fingerprint and at least one path component"),
            ("a last step not hardened", soft.text(), "the last component of its origin's path is not hardened"),
            ("another depth", where.text(depth=len(where.steps) + 1), "its depth or child number is not that of its origin's path"),
            ("a path too short", where.text(path="/" + where.path.split("/", 1)[1]),
             "its depth or child number is not that of its origin's path"),
            ("another child number", where.text(number=last ^ 1), "its depth or child number is not that of its origin's path"),
            ("a path after it", text + "/0", not_key), ("a wildcard after it", text + "/*", not_key),
            ("a branch after it", text + "/<0;1>/*", not_key))]
    for what, given, needle in cases:
        out, made = desk.setup(given)
        says(made, 1, needle, f"the ceremony took {what}")
        insist(not out.exists(), "a refused assembly left its folder")
        insist("prv" not in made.stdout + made.stderr, "a refusal shows the private key it was given")
    # An equivalent spelling of the origin gives the same file.
    spelled = desk.make(keyed(user.text(fingerprint=user.fingerprint.upper(), path="/" + user.path.replace("'", "h"))))[0]
    insist((spelled / "sealed" / POLICY).read_bytes() == (desk.sealed / POLICY).read_bytes(),
           "another spelling of the user's origin gave another file")
    return len(cases)


def escape_wallets(desk):
    """CNF-196: setup names each answer that is yes. Mainnet is refused before any pairing, and a test network warned."""
    one, *_ = keys = [f"{account.text()}/*" for account in (desk.escape, *desk.beside)]
    alone, early = "one key alone can spend from it", "it can be spent without a relative lock of fourteen days"
    for descriptor, found in ((c.checksum(f"wpkh({one})"), f"{alone}, and {early}"),
                              (c.checksum(f"wsh(and_v(v:older(2016),pk({one})))"), alone), (k.multisig(keys), early),
                              (k.locked_multisig(keys), None)):
        out, made = desk.setup(desk.spec(option=False) | {"escape_descriptor": descriptor})
        said = [line for line in made.stderr.splitlines() if "mainnet refuses" in line]
        refused = bool(found) and desk.network == "bitcoin"
        insist((made.returncode == 1, not desk.paired, not out.exists()) == (refused,) * 3,
               f"setup on {desk.network} with {descriptor}: exit {made.returncode}: {made.stderr[-400:]}")
        insist(not found and not said or len(said) == 1 and said[0].endswith(
            f"mainnet refuses this escape wallet: {found}" + "." * (not refused)) and said[0].startswith("WARNING: ") is not refused,
            f"setup on {desk.network} said this of {descriptor}: {said}")


def corpus(desk):
    """CNF-187: each other text of the file, with its index entry refreshed so that it reaches the check."""
    vault, n = desk.vault, len(desk.guardians)
    policy = json.loads(vault["wallet_policy_json"])
    keys, template = policy["keys"], policy["descriptor_template"]
    write = lambda template=template, keys=keys, **more: json.dumps(
        {"descriptor_template": template, "keys": keys} | more, separators=(",", ":"))
    put = lambda index, text: write(keys=[*keys[:index], text, *keys[index + 1:]])
    swapped = [keys[0], keys[2], keys[1], *keys[3:]]
    exchanged = template.replace("@1/", "@x/").replace("@2/", "@1/").replace("@x/", "@2/")
    stranger = Account(seed("stranger"), desk.user.path, desk.network)
    guardian = c.base58check
    member = next(held for held in desk.guardians if c.hash160(bytes.fromhex(held.parent_pubkey))[:4].hex() == keys[1][1:9])
    point, label = bytes.fromhex(member.parent_pubkey), keys[1].split("]")[0] + "]"
    made = lambda chain=c.GUARDIAN_CHAIN, depth=0, parent=bytes(4): label + guardian(
        struct.pack(">IB", VERSIONS[desk.network], depth) + parent + bytes(4) + chain + point)
    insist(made() == keys[1], "the harness makes another guardian item")
    impostor = c.public(seed("impostor"))
    own = f"[{c.hash160(impostor)[:4].hex()}/0]" + guardian(
        struct.pack(">IB", VERSIONS[desk.network], 0) + bytes(8) + c.GUARDIAN_CHAIN + impostor)
    lock = str(vault["recovery_timelock"])
    cases = {
        "guardians exchanged in keys": (write(keys=swapped), "child:1"),
        "another user key": (put(0, stranger.text()), "child:0"), "another guardian": (put(1, own), "child:1"),
        "another recovery key": (put(n + 2, stranger.text()), f"child:{n + 2}"),
        "guardians exchanged in the template": (write(template=exchanged), "not-canonical"),
        "guardians exchanged in both": (write(template=exchanged, keys=swapped), "child:1"),
        "another threshold": (write(template=template.replace(f"multi({vault['threshold']},@1", "multi(1,@1")), "not-canonical"),
        "another lock": (write(template=template.replace(lock, str(int(lock) + 1))), "not-canonical"),
        "the long branch": (write(template=template.replace("/**", "/<0;1>/*")), "not-canonical"),
        "the branches exchanged": (write(template=template.replace("/**", "/<1;0>/*")), "not-canonical"),
        "another chain code": (put(1, made(chain=seed("chain"))), "key-text:1"),
        "another depth": (put(1, made(depth=1, parent=b"\1\2\3\4")), "key-text:1"),
        "another guardian origin": (put(1, keys[1].replace("/0]", "/1]")), "key-text:1"),
        "a guardian without origin": (put(1, keys[1].split("]")[1]), "key-text:1"),
        "one key less": (write(keys=keys[:-1]), "key-count"), "one key more": (write(keys=[*keys, keys[-1]]), "key-count"),
        "a third member": (write(name="vault"), "members"),
        "the other order": (json.dumps({"keys": keys, "descriptor_template": template}, separators=(",", ":")), "not-canonical"),
        "a space": (json.dumps(policy, separators=(", ", ":")), "not-canonical"),
        "a final newline": (write() + "\n", "not-canonical"),
        "an escape": (write().replace("wsh(", "\\u0077sh(", 1), "not-canonical"),
        "another spelling of an origin": (put(0, keys[0].replace("'", "h")), "key-text:0"),
        "a number for a key": (write().replace(f'"{keys[-1]}"', "1"), "members"), "nothing": ("", "json"),
        "one byte over the limit": (write().ljust(16385), "larger than the 16384 bytes MAN-33 allows")}
    for what, (text, code) in cases.items():
        copy = desk.edited(lambda _: text)
        shown = "artifact:wallet-policy.json:oversized" if "larger" in code else f"wallet-policy:{code}\n"
        says(desk.run(desk.verifier, "verify", copy), 1, shown, f"offline verification of a policy file with {what}")
        says(desk.run(desk.operator, "backup", "verify", copy), 1, f"wallet-policy.json: {'' if 'larger' in code else 'wallet-policy:'}{code}",
             f"backup verify of a policy file with {what}")
        says(desk.run(desk.operator, "backup", "challenge", "--sealed", copy, "--out", copy / "challenge"), 1,
             f"wallet-policy.json: {'' if 'larger' in code else 'wallet-policy:'}{code}", f"a challenge from a policy file with {what}")
        insist(not (copy / "challenge").exists(), "a refused challenge left its file")
        # OPR-10: no other command reads what is in the file.
        says(desk.run(desk.operator, "receive", "--sealed", copy), 0, vault["address"], "a command that does not read the file")
    # Nothing binds the fingerprint of a person's origin.
    passed = desk.edited(lambda _: put(0, desk.user.text(fingerprint="0a0b0c0d")))
    says(desk.run(desk.verifier, "verify", passed), 0, vault["wallet_id"], "another fingerprint of the user key")
    says(desk.run(desk.operator, "backup", "verify", passed), 3, "ok: wallet-policy.json", "another fingerprint of the user key")
    unlisted, gone, both, bare = (desk.edited(lambda text: text) for _ in range(4))
    desk.reindex(unlisted, {POLICY: None})
    (gone / POLICY).unlink()
    (bare / "backup-index.json").unlink()
    index, unread = gone / "backup-index.json", desk.edited(lambda text: text)
    whole = index.read_text()
    offline = lambda folder, code, what: says(desk.run(desk.verifier, "verify", folder), 1, f"{code}\n", f"offline verification of {what}")
    challenge = lambda folder, reason, what: says(desk.run(
        desk.operator, "backup", "challenge", "--sealed", folder, "--out", folder / "challenge"), 1, reason, f"a challenge from {what}")
    for folder, what in ((unlisted, "a set whose index does not name the policy file"), (bare, "a set with the policy file and no index")):
        offline(folder, "backup-index:wallet-policy-unlisted", what)
        challenge(folder, "wallet-policy.json: backup-index.json does not name it", what)
    offline(gone, "artifact:wallet-policy.json:missing", "a set that lost its policy file")
    for text, code, reason in (("", "backup-index:json", "backup-index:json: "), ("[]", "backup-index:json", "backup-index:json: "),
                               (whole.replace('"files"', '"file"'), "backup-index:members", "backup-index:members: "),
                               (json.dumps({"files": {POLICY: 1}}), "backup-index:members", "backup-index:members: "),
                               (whole.replace("{", '{"files":{},', 1), "backup-index:json", "backup-index:json: "),
                               (whole.ljust(16385), "artifact:backup-index.json:oversized", "larger than the 16384 bytes MAN-33 allows")):
        (unread / "backup-index.json").write_text(text)
        offline(unread, code, "a set with an index that cannot be read")
        challenge(unread, reason, "a set with an index that cannot be read")
    says(desk.run(desk.operator, "backup", "verify", unlisted), 1, "wallet-policy.json: not part of the sealed set", "a file without an entry")
    says(desk.run(desk.operator, "backup", "verify", gone), 1, "wallet-policy.json: missing from the backup", "an entry without its file")
    says(desk.run(desk.operator, "backup", "challenge", "--sealed", gone, "--out", gone / "challenge"), 1,
         "wallet-policy.json: missing from the sealed set", "a challenge from a set that lost its policy file")
    index.write_text(whole.ljust(16385))
    says(desk.run(desk.operator, "backup", "challenge", "--sealed", gone, "--out", gone / "challenge"), 1,
         "backup-index.json: larger than the 16384 bytes MAN-33 allows", "a challenge over an index beyond its limit")
    index.write_text(whole)
    os.mkfifo(gone / POLICY)
    says(desk.run(desk.operator, "backup", "challenge", "--sealed", gone, "--out", gone / "challenge"), 1,
         "wallet-policy.json: not a regular file", "a challenge from a set whose policy file is a pipe")
    (both / POLICY).unlink()
    desk.reindex(both, {POLICY: None})
    says(desk.run(desk.operator, "backup", "verify", both), 3, "no wallet policy file", "a set that lost the file and its entry")
    says(desk.run(desk.verifier, "verify", both), 0, vault["wallet_id"], "offline verification without the file and its entry")
    return len(cases)


def independence(desk):
    """CNF-188: one more shared key or fingerprint in an otherwise valid input."""
    spec, network = desk.spec(), desk.network
    user, cold = desk.user, desk.recovery
    single = lambda text, tail="/*": c.checksum(f"wpkh({text}{tail})")
    colds = lambda *texts: spec | {"recovery_xpubs": list(texts)}
    named = lambda account, fingerprint: account.text(fingerprint=fingerprint)
    escape = lambda text: spec | {"escape_descriptor": desk.escaping(text)}
    hot = lambda text: spec | {"hot_allowlist": [single(text)]}
    held = desk.guardians[0]
    parent = bytes.fromhex(held.parent_pubkey)
    guardian_print = c.hash160(parent)[:4].hex()
    middle, chain = c.child(bytes.fromhex(desk.vault["guardians"][0]["parent_secret"]), c.GUARDIAN_CHAIN, 0)
    # The guardian's /0 key as an extended key of its own, which derives the signing key.
    below = c.base58check(struct.pack(">IB", VERSIONS[network], 1) + c.hash160(parent)[:4] + bytes(4) + chain + c.public(middle))
    texts = [account.text() for account in cold]
    print_, cross = "independence:fingerprint", "independence:key-intersection"
    cases = {
        "the user and a recovery key share a fingerprint": (colds(named(cold[0], user.fingerprint), *texts[1:]), print_),
        "two recovery keys share a fingerprint": (colds(texts[0], named(cold[1], cold[0].fingerprint), texts[2]), print_),
        "a guardian and the user share a fingerprint": (spec | {"user_xpub": named(user, guardian_print)}, print_),
        "the user and the escape wallet share a fingerprint": (escape(named(desk.escape, user.fingerprint)), print_),
        "a recovery key and the escape wallet share a fingerprint": (escape(named(desk.escape, cold[2].fingerprint)), print_),
        "a guardian and the escape wallet share a fingerprint": (escape(named(desk.escape, guardian_print)), print_),
        "a recovery key and the Hot wallet share a fingerprint": (hot(named(desk.hot, cold[1].fingerprint)), print_),
        "one account for the user and a recovery key": (colds(named(user, "0a0b0c0d"), *texts[1:]), "template:duplicate-key"),
        "one account for a vault key and the escape wallet": (escape(named(user, "0a0b0c0d")), cross),
        "one account for a vault key and the Hot wallet": (hot(named(user, "0a0b0c0d")), cross),
        "an escape key that derives a guardian's key": (escape(f"[0a0b0c0d/0/0]{below}"), cross),
        "a Hot key that derives a guardian's key": (hot(f"[0a0b0c0d/0/0]{below}"), cross),
        "the coordinator key is a parent key": (spec | {"coordinator_auth_pubkey": c.public(user.secret).hex()}, cross),
        "the coordinator key is a guardian's parent key": (spec | {"coordinator_auth_pubkey": held.parent_pubkey}, cross)}
    if network != "bitcoin":
        below = Account(seed("escape"), desk.escape.path + "/1", network)
        out, made = desk.setup(spec | {"escape_descriptor": k.multisig(
            [f"{desk.beside[0].text()}/*", f"{desk.escape.text()}/0/*", f"{below.text(fingerprint='0a0b0c0d')}/*"])})
        says(made, 0, "Vault ready", "an escape cosigner under another child of a second one's key")
        insist("extended key can be an unhardened child of the key that another cosigner shows" in
               (out / "record" / "independence.txt").read_text(), "independence.txt lacks a limit of the check")
    for what, (given, needle) in cases.items():
        out, made = desk.setup(given)
        says(made, 1, needle, f"the ceremony took this input: {what}")
        insist(not out.exists(), "a refused assembly left its folder")
    out, made = desk.setup(hot(named(desk.hot, user.fingerprint)))
    says(made, 0, "Vault ready", "the user key and the Hot wallet on one device")
    evidence = (out / "record" / "independence.txt").read_text().splitlines()
    insist("user shares its master fingerprint with hot_allowlist[0]: recorded, not refused" in evidence,
           "independence.txt does not record the fingerprint that the user key shares with the Hot wallet")
    insist(all(f"{role} ancestor_key {c.public(secret).hex()}" in evidence and f"{role} master_fingerprint {account.fingerprint}" in evidence
               for role, account in (("user", user), *((f"recovery[{i}]", account) for i, account in enumerate(cold)))
               for secret in (account.secret, c.child(account.secret, account.chain, 0)[0])),
           "independence.txt lacks an ancestor or a fingerprint of a vault key")
    return len(cases)


def challenged(desk):
    """`CNF-189` for `backup challenge`: the three recovery keys' fields and no other, and a second holder's
    signature beside the first."""
    vault, secrets = desk.vault, [account.definite for account in desk.recovery]
    plain, proof = desk.fresh(), desk.root / "challenge.psbt"
    shutil.copytree(desk.sealed, plain)
    (plain / POLICY).unlink()
    (plain / "backup-index.json").unlink()
    for folder, given in ((plain, {}), (desk.sealed, hints(*vault["recovery"]))):
        proof.unlink(missing_ok=True)
        says(desk.run(desk.operator, "backup", "challenge", "--sealed", folder, "--out", proof), 0, "challenge ", "a challenge")
        top, (row,), outputs = j.psbt_maps(proof.read_text())
        fields = {key[1:]: value for key, value in row.items() if key[:1] == b"\x06"}
        insist(fields == given and top.keys() == {b"\0"} and outputs == [{}] and row.keys() - {b"\x06" + key for key in given} ==
               {b"\1", b"\3", b"\5"}, f"a challenge has other fields than OPR-94 names: {row}")
    if desk.network == "bitcoin":
        return
    for index in (0, 2):
        c.write_private(desk.root / "cold.key", secrets[index].hex() + "\n")
        says(desk.run(desk.operator, "test-sign", "--sealed", desk.sealed, "--key", desk.root / "cold.key", "--psbt", proof), 0,
             "signed ", "a holder's signature on a challenge")
    good = proof.read_text()
    top, (row,), outputs = j.psbt_maps(good)
    for what, text, reason in (
            ("a global extended key", j.psbt_text(top | {b"\1" + bytes(78): bytes(4)}, [row], outputs), "carries a global extended public key"),
            ("a finalized input", j.psbt_text(top, [row | {b"\x08": b"\0"}], outputs), "has a finalized input")):
        proof.write_text(text)
        says(desk.run(desk.operator, "test-sign", "--sealed", desk.sealed, "--key", desk.root / "cold.key", "--psbt", proof), 1,
             reason, f"the signer took a file with {what}")
        says(desk.run(desk.operator, "backup", "verify", desk.sealed, "--cold-proof", proof), 1, reason,
             f"backup verify took a proof with {what}")
    proof.write_text(good)
    says(desk.run(desk.operator, "backup", "verify", desk.sealed, "--cold-proof", proof), 3, "ok: recovery keys at positions [0, 2]",
         "backup verify of a proof with derivation fields")


def beyond(desk, branch, index):
    """The script of the wallet policy at another branch or index, and the user key's true hint for it."""
    def key(secret, chain):
        middle, chain = c.child(secret, chain, branch)
        return c.public(c.child(middle, chain, index)[0])

    user, *cold = (key(account.secret, account.chain) for account in (desk.user, *desk.recovery))
    nodes = {bytes.fromhex(held.signing_pubkey): key(bytes.fromhex(row["parent_secret"]), c.GUARDIAN_CHAIN)
             for held, row in zip(desk.guardians, desk.vault["guardians"], strict=True)}
    # The policy keeps the order of its keys, which is that of the vault's own definite ones.
    texts = [point.hex() for point in (user, *(nodes[known] for known in sorted(nodes)), *cold)]
    other = SimpleNamespace(manifest={"vault_descriptor": " ".join(texts), "recovery_timelock": desk.vault["recovery_timelock"]})
    return j.vault_script(other), {user: desk.user.derivation[:-8] + l.le(branch, 4) + l.le(index, 4)}


def unshown(desk):
    """`CNF-190` and `CNF-191`: what a device's screen leaves out or cannot know, and who refuses it."""
    vault, own = desk.vault, hints(desk.vault["user"])
    held = SimpleNamespace(user=desk.user.definite, manifest=json.loads((desk.sealed / "manifest.json").read_text()))
    ours = j.vault_script(held)
    first = lambda account: c.public(c.child(account.secret, account.chain, 0)[0])
    wallet = lambda account: b"\0\x14" + c.hash160(first(account))
    hot, escape = wallet(desk.hot), wallet(desk.escape)
    if desk.network == "bitcoin":
        keys = b"".join(b"\x21" + first(account) for account in (desk.escape, *desk.beside))
        escape = b"\0\x20" + c.sha256(b"\x52" + keys + b"\x53\xaf\x02\xe0\x07\xb2")
    parent = l.tx_bytes(bytes(range(36)), b"\xff" * 4, [l.txout(j.COIN, ours), l.txout(j.COIN, ours)])
    coin, other = ((l.hash256(parent)[::-1].hex(), index, j.COIN) for index in (0, 1))
    sat = 10_000

    def member(outputs, marked=(), extra=None, spent=coin):
        """A signed file over one coin, its full parent and OPR-94's fields included, as a device returns it."""
        text, _ = j.psbt(held, [spent], [l.txout(*output) for output in outputs])
        top, inputs, rows = j.psbt_maps(j.with_hints(text, own, *marked))
        for index, hint in (extra or {}).items():
            rows[index].update({b"\2" + key: value for key, value in hint.items()})
        return j.psbt_text(top, [{b"\0": parent} | row for row in inputs], rows)

    def unsigned(text):
        top, inputs, rows = j.psbt_maps(text)
        return j.psbt_text(top, [{key: value for key, value in row.items() if key[:1] != b"\2"} for row in inputs], rows)

    def request(*members):
        names = ("spend", "escape") if len(members) == 2 else ("refresh",)
        body = {"wallet_id": vault["wallet_id"]} | dict(zip(names, map(unsigned, members)))
        path = desk.root / "request.json"
        path.write_text(json.dumps({names[0]: body}))
        return desk.run(desk.verifier, "validate", desk.sealed, path)

    auth = desk.root / "core.auth"
    c.write_private(auth, "fixture:fixture\n")

    def submit(*members):
        """No request leaves: each run ends at its refusal or at the confirmation nobody types."""
        flags = []
        for name, text in zip(("--hot", "--escape") if len(members) == 2 else ("--psbt",), members):
            path = desk.root / name[2:]
            path.write_text(text)
            flags += [name, path]
        return desk.run(desk.operator, "spend" if len(members) == 2 else "refresh", "submit", "--sealed", desk.sealed, "--key",
                        desk.root / "missing", *flags, "--core", "127.0.0.1:1", "--core-auth", auth, "--journal", desk.root / "journal",
                        "--watch-grace-secs", 240, "--valid-secs", 60)

    pay, sweep = member([(1_000_000, hot), (j.COIN - 1_000_000 - sat, ours)], (1,)), member([(j.COIN - sat, escape)])
    says(request(pay, sweep), 0, "", "the validator refused a planned Spend with derivation fields")
    passed = submit(pay, sweep)
    insist(passed.returncode == 1 and "not confirmed: nothing was sent" in passed.stderr, f"spend submit refused a planned Spend: {passed.stderr}")
    count = 0
    for branch, index in ((1, 0), (1, 7), (0, 1)):
        script, hint = beyond(desk, branch, index)
        for extra, code in ((hint, "CHANGE_NOT_DERIVABLE"), ({}, "DEST_NOT_ALLOWED")):
            rest = (sat * 10, script)
            for files in ((member([(1_000_000, hot), (j.COIN - 1_000_000 - sat * 11, ours), rest], (1,), {2: extra}), sweep),
                          (pay, member([(j.COIN - sat * 11, escape), rest], (), {1: extra})),
                          (member([(j.COIN - sat, script)], (), {0: extra}),)):
                says(request(*files), 1, code, f"the validator took an output to branch {branch} at index {index}")
                says(submit(*files), 1, code, f"submit took an output to branch {branch} at index {index}")
                count += 1
    top, inputs, rows = j.psbt_maps(pay)
    for what, files, reason in (
            ("an Escape that nobody signed", (pay, unsigned(sweep)), "input 0 lacks the user's signature"),
            ("an Escape over another coin", (pay, member([(j.COIN - sat, escape)], spent=other)), "stage-3:group:"),
            ("the Hot in both places", (pay, pay), "stage-3:group:self-pair"),
            ("a global extended key", (j.psbt_text(top | {b"\1" + bytes(78): bytes(4)}, inputs, rows), sweep), "carries a global extended public key"),
            ("a finalized input", (j.psbt_text(top, [row | {b"\x08": b"\0"} for row in inputs], rows), sweep), "has a finalized input")):
        says(submit(*files), 1, reason, f"spend submit took {what}")
        if "lacks" not in reason:
            says(request(*files), 1, "", f"the validator took {what}")
        count += 1
    alone = desk.run(desk.operator, "spend", "submit", "--sealed", desk.sealed, "--key", desk.root / "missing", "--hot", desk.root / "hot",
                     "--core", "127.0.0.1:1", "--core-auth", auth, "--journal", desk.root / "journal", "--watch-grace-secs", 240, "--valid-secs", 60)
    says(alone, 2, "--escape is required", "spend submit took a Hot without an Escape")
    return count


def successors(desk):
    """`OPS-59`, `OPR-93`: the next vault takes no key that this one used for anything, except the same wallet in the
    same place, and it verifies as a whole."""
    old, wallet = desk.spec(option=False), lambda account: c.checksum(f"wpkh({account.text()}/*)")
    point = lambda scalar: c.public(scalar).hex()
    fresh = lambda name: Account(seed(f"next {name}"), desk.hot.path, desk.network)
    last = point(c.child(desk.hot.secret, desk.hot.chain, old["policy"]["max_derivation_index"])[0])
    held, own = desk.guardians, [c.HeldKey(c.sha256(b"next %d" % index)) for index in range(5)]
    new = old | {"coordinator_auth_pubkey": point(seed("next coordinator")), "user_pubkey": point(seed("next user")),
                 "recovery_pubkeys": [point(seed(f"next {index}")) for index in range(3)],
                 "escape_descriptor": wallet(fresh("escape")), "hot_allowlist": [wallet(fresh("hot"))],
                 "guardians": [row | {"signing_pubkey": key.signing_pubkey, "channel_pubkey": key.channel_pubkey,
                                      "parent_pubkey": key.parent_pubkey}
                               for row, key in zip(old["guardians"], own, strict=True)]}
    colds = lambda key: {"recovery_pubkeys": [*new["recovery_pubkeys"][:2], key]}
    same = {name: old[name] for name in ("hot_allowlist", "escape_descriptor")}
    plan = lambda *words, **options: desk.run(desk.operator, "retire", "plan", "--sealed", first, *words, **options)
    first, whole = desk.make(old)[0] / "sealed", "none of its 15 keys appears in this vault"
    for what, change, code, reason in (
            ("new keys alone", {}, 0, whole + ", nor does a key of its Hot and escape wallets\n"),
            ("both wallets again", same, 0, whole + ". The keys of its Hot wallet 0 and escape wallet are not compared"),
            ("the two wallets in each other's place", {"hot_allowlist": [old["escape_descriptor"]], "escape_descriptor": old["hot_allowlist"][0]},
             1, "Hot wallet 0 key is this vault's escape wallet key"),
            ("the last Hot key as a cold key", colds(last), 1, "is this vault's Hot wallet 0 key"),
            ("the last Hot key as a cold key beside that wallet", colds(last) | {"hot_allowlist": old["hot_allowlist"]},
             1, "is this vault's Hot wallet 0 key"),
            ("the user key as a cold key", colds(old["user_pubkey"]), 1, "is this vault's user key"),
            ("a cold key as the user key", {"user_pubkey": old["recovery_pubkeys"][1]}, 1, "user key is this vault's recovery key 1"),
            ("a shorter lock", {"recovery_timelock": old["recovery_timelock"] - 1}, 1, "is shorter than this vault's")):
        desk.guardians = own
        folder, record = desk.make(new | change)[0] / "sealed", desk.fresh()
        says(plan("--successor", folder, "--record", record), code, reason, f"a successor with {what}")
        insist(record.exists() is not bool(code), f"the record of a plan: {what}")
    desk.guardians = held
    twice = desk.make(old | {"user_pubkey": last})[0] / "sealed"
    desk.guardians = own
    next_ = desk.make(new | {"hot_allowlist": old["hot_allowlist"]})[0] / "sealed"
    desk.guardians = held
    says(desk.run(desk.operator, "retire", "plan", "--sealed", twice, "--successor", next_), 1, "is this vault's user key",
         "a successor whose Hot wallet, which stays, has the user key of this vault")
    (folder / "configuration.toml").unlink()
    says(plan("--successor", folder), 1, "configuration.toml: missing", "a successor without one of its files")
    record = desk.fresh()
    says(plan("--record", record, largest=100), 1, "cannot write", "a record cut short")
    insist(not record.exists(), "a plan left a part of its record")


def run(root, bin, vault):
    """Run the published vault and its corresponding definite-key setup."""
    folder = root / vault["network"]
    folder.mkdir(mode=0o700)
    desk = Desk(folder, (bin / "btc-policy-operator").resolve(), (bin / "btc-policy-verify").resolve(), vault)
    published(desk)
    confirmed(desk)
    short_hold(desk)
    escape_wallets(desk)
    counts = refused(desk), corpus(desk), independence(desk), unshown(desk)
    challenged(desk)
    if desk.network == "signet":
        successors(desk)
    print(f"{vault['network']}: the published file, the shared descriptor artifacts without the option, the confirmed "
          f"timelock, {counts[0]} refused "
          f"inputs, {counts[1]} refused files and {counts[2]} shared keys or fingerprints, "
          f"the challenge's fields and {counts[3]} files that a device could sign: PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, default=ROOT / ".lake/build/bin")
    args = parser.parse_args()
    with c.ram_folder("btc-policy-hardware-") as root, ThreadPoolExecutor(len(VAULTS)) as pool:
        list(pool.map(lambda vault: run(root, args.bin, vault), VAULTS))
    print("hardware: PASS")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"hardware: {error}", file=sys.stderr)
        sys.exit(1)
