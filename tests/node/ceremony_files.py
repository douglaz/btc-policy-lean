"""The public files of `ceremony assemble`, `ceremony seal` and `backup verify`, on one sealed set.

`WIR-14` and `WIR-15`: the published ceremony input assembles into the published template, byte for
byte. `MAN-28`: `independence.txt` records the check. `MAN-32`, `MAN-40`: folders are 0700 and files
0600 under any umask, and no reader refuses a public file for its mode. `MAN-33`: each file's byte
limit, and the closed `backup-index.json`. `MAN-35`, `MAN-41`, `OPR-92`: the template check, with the
guardian's own timing rules, at assembly, at the seal and in `backup verify`. `OPR-12`: `recover`
still reads a set sealed before `WIR-1`, `MAN-33` and `MAN-39` had these limits, or with one channel
key for two guardians."""

import json
from pathlib import Path
import shutil
import subprocess

import ceremony as c
from ceremony import insist

TESTS = Path(__file__).resolve().parents[1]
PUBLISHED = TESTS / "vectors/ceremony"
LIMITS = {"manifest.json": 131072, "node-0.toml": 262144, "descriptor.txt": 16384, "descriptor-backup.json": 16384,
          "backup-index.json": 16384, "wallet-id.txt": 256, "manifest-hash.txt": 256, "coordinator-auth.pubkey": 256}
SAFE = 2**53 - 1


class Desk:
    """Runs the operator over copies of one assembly folder and its sealed set."""

    def __init__(self, root, operator, vault):
        self.root, self.operator, self.sealed = root / "files", operator, vault.sealed
        self.root.mkdir(mode=0o700)
        self.spec = json.loads((vault.sealed.parent / "ceremony.json").read_text())
        self.count = 0

    def run(self, *args, umask=-1):
        """The line on standard input confirms an assembly, and no other command here reads it."""
        return subprocess.run([str(part) for part in (self.operator, *args)], cwd=self.root, env={}, input=b"yes\n",
                              capture_output=True, timeout=120, umask=umask)

    def fresh(self, source=None):
        self.count += 1
        path = self.root / f"case-{self.count}"
        if source:
            shutil.copytree(source, path, ignore=lambda folder, _: ["sealed"] if Path(folder) == source else [])
            path.chmod(0o700)
        return path

    def assemble(self, spec, **options):
        """`spec` as an object, or as the exact text of the input."""
        given, out = self.root / "ceremony.json", self.fresh()
        given.write_text(spec if isinstance(spec, str) else c.dump(spec))
        return out, self.run("ceremony", "assemble", "--spec", given, "--out", out, **options)

    def assembly(self, edit=lambda spec: spec):
        """The endorsed assembly folder with its `ceremony.json` edited, and what the seal says of it."""
        folder = self.fresh(self.sealed.parent)
        path = folder / "ceremony.json"
        path.write_text(c.dump(edit(json.loads(path.read_text()))))
        return folder, self.run("ceremony", "seal", "--assembly", folder)

    def verify(self, edit, reindex=()):
        """`backup verify` on a copy that `edit` changed, with the hashes of `reindex` refreshed."""
        folder = self.fresh(self.sealed)
        edit(folder)
        index = folder / "backup-index.json"
        if reindex:
            table = json.loads(index.read_text())
            table["files"] |= {name: c.sha256((folder / name).read_bytes()).hex() for name in reindex}
            index.write_text(json.dumps(table))
        return self.run("backup", "verify", folder)


def says(result, code, needle, what):
    text = (result.stderr if code in (1, 2) else result.stdout).decode()
    insist(result.returncode == code and needle in text,
           f"{what}: exit {result.returncode}, {(result.stdout + result.stderr).decode()[-400:]!r}")


def check(root, operator, vault):
    desk = Desk(root, operator, vault)
    published(desk)
    modes(desk)
    limits(desk)
    index(desk)
    templates(desk)
    local_values(desk)
    older_sets(desk)
    print("ceremony files: published template, independence record, modes, byte limits, closed index, template "
          "check at assembly, seal and backup, older sets in recover: PASS")


def published(desk):
    out, made = desk.assemble((PUBLISHED / "ceremony.json").read_text())
    template = (PUBLISHED / "node-2.unsigned.toml").read_bytes()
    insist(made.returncode == 0 and (out / "node-2.unsigned.toml").read_bytes() == template,
           f"WIR-14's input did not assemble into WIR-15's template: {made.stderr[:300]!r}")
    custody = "WARNING: an escape wallet that shares a seed with another wallet"
    insist(custody in made.stderr.decode() and "a relative lock of at least 2016 blocks" in made.stderr.decode() and "shares a seed" not in made.stdout.decode(), f"the custody warning: {made}")
    for line in ("hold_secs 86400 (24 h 00 min)", "duress_delay_secs 43200 (12 h 00 min)", "learn of coins that arrive there. No sweep is sent before the quiet time is over, and nobody is told when the "
                 "duress PIN is used. So help comes only after that, and only if the sweep goes through.",
                 "duress_delay_secs 43200 is a ceiling",
                 "Lockdown comes no earlier than 43200 s", "recovery timelock: 180.00 days"):
        says(made, 0, line, "the assembly did not state MAN-29's advice")
    manifest, spec = json.loads((out / "manifest.json").read_text()), json.loads((out / "ceremony.json").read_text())
    evidence = (out / "independence.txt").read_text()
    rows = evidence.splitlines()
    held = [("user", spec["user_pubkey"]), ("coordinator", spec["coordinator_auth_pubkey"]),
            *((f"node[{node['node_id']}]", node["signing_pubkey"]) for node in manifest["nodes"])]
    insist(all(f"{role} {key}" in rows for role, key in held)
           and all(any(row.startswith("recovery[") and row.endswith(key) for row in rows)
                   for key in spec["recovery_pubkeys"]), "independence.txt lacks a compared key")
    expressions = [text for text in spec["escape_descriptor"].split("(2,")[1].rstrip(")").split(",")]
    insist(all(f"  key_expression {text}" in rows and f"  master_fingerprint {text[1:9]}" in rows
               for text in (*expressions, spec["hot_allowlist"][0][5:-1])), "independence.txt lacks a key expression")
    # Last child of each published key expression, computed with the independent destination vector reader.
    last_children = (
        "028124d7de0511d5f1d240de04c88e26f7cb9ba12c149431fe3ff63a4fc1e9aaf8",
        "038ed113e37916e17ffc0b3b994da5f275246237b809b67b11dce55ba98a879187",
        "03b893f5c6759a2dae6abcd3d9b95c8efeb9790c8e06ae77943abd1faa7dc9bb88",
        "036ae02e3f0f8893fc377a7113b74cd56b3703b9e5e2d00e6c6ecf939886b76c2c",
    )
    derived = [row for row in rows if row.startswith("  derived_key ")]
    insist(len(derived) == 4 * 1001 and all(f"  derived_key {key}" in derived for key in last_children),
           "independence.txt lacks a derived key")
    insist(rows.count("  verdict pass: no equal key and no shared master fingerprint") == 3
           and "overall_verdict pass: 3 cosigners checked" in rows
           and "scanned_range 0 to 1000 inclusive, on every branch" in rows
           and rows.count("  branch[0] <key>/*, indexes 0 to 1000") == 4
           and f"manifest_hash {manifest['manifest_hash']}" in rows
           and "does not establish seed independence or physical device separation" in evidence,
           "independence.txt lacks a range, a branch, a verdict or its limits")
    insist((desk.sealed.parent / "independence.txt").exists() and not (desk.sealed / "independence.txt").exists(),
           "independence.txt belongs to the assembly and not to the sealed set")


def modes(desk):
    def check_modes(folder):
        wrong = [path for path in folder.iterdir() if path.is_file() and path.stat().st_mode & 0o777 != 0o600]
        for path in wrong:
            path.chmod(0o600)  # so that the cleanup can wipe it
        insist(folder.stat().st_mode & 0o777 == 0o700 and not wrong,
               f"modes are not 0700 and 0600: {folder.stat().st_mode & 0o777:o} {[path.name for path in wrong]}")

    for umask in (0, 0o077, 0o777):
        out, made = desk.assemble(desk.spec, umask=umask)
        insist(made.returncode == 0, f"assembly under umask {umask:o}: {made.stderr[:300]!r}")
        check_modes(out)
        folder = desk.fresh(desk.sealed.parent)
        sealed = desk.run("ceremony", "seal", "--assembly", folder, umask=umask)
        insist(sealed.returncode == 0, f"seal under umask {umask:o}: {sealed.stderr[:300]!r}")
        check_modes(folder / "sealed")
    for mode in (0o644, 0o666):
        folder = desk.fresh(desk.sealed.parent)
        for path in folder.iterdir():
            path.chmod(mode)
        says(desk.run("ceremony", "seal", "--assembly", folder), 0, "sealed", f"the seal refused files of mode {mode:o}")
        says(desk.verify(lambda copy: [path.chmod(mode) for path in copy.iterdir()]), 3, "ok:",
             f"backup verify refused files of mode {mode:o}")


def pad(path, size):
    path.write_bytes(path.read_bytes().ljust(size))


def limits(desk):
    """At its limit a file is judged by its content. One byte more is refused before that."""
    over = lambda name, limit: f"{name}: larger than the {limit} bytes MAN-33 allows"
    for name, limit in LIMITS.items():
        says(desk.verify(lambda copy: pad(copy / name, limit + 1)), 1, over(name, limit), f"a file over its limit: {name}")
        at_limit = desk.verify(lambda copy: pad(copy / name, limit))
        insist(b"larger than" not in at_limit.stderr, f"a file at its limit was refused for its size: {name}")
    text = c.dump(desk.spec)
    out, made = desk.assemble(text.ljust(262144))
    insist(made.returncode == 0 and (out / "ceremony.json").stat().st_size == 262144,
           f"a ceremony input at its limit was refused: {made.stderr[:300]!r}")
    says(desk.assemble(text.ljust(262145))[1], 1, over("ceremony.json", 262144), "a ceremony input over its limit")
    for name, limit in (("ceremony.json", 262144), ("endorsement-0.txt", 256)):
        for size, code, needle in ((limit, 0, "sealed"), (limit + 1, 1, over(name, limit))):
            folder = desk.fresh(desk.sealed.parent)
            pad(folder / name, size)
            says(desk.run("ceremony", "seal", "--assembly", folder), code, needle, f"the seal with {name} of {size} bytes")
    # The template spells each element with a space more than this input does.
    long = json.dumps(desk.spec | {"pin_attempt_budget": {"backoff_schedule": [0] * 90000}}, separators=(",", ":"))
    out, made = desk.assemble(long)
    says(made, 1, "refusing to write node-0.unsigned.toml", "a template over its limit was written")
    insist(not out.exists(), "a refused template left its folder")


def index(desk):
    def edited(edit):
        def apply(copy):
            path = copy / "backup-index.json"
            path.write_text(edit(path.read_text()))
        return desk.verify(apply)

    first = '"descriptor.txt"'
    digest = json.loads((desk.sealed / "backup-index.json").read_text())["files"]["descriptor.txt"]
    for what, edit, needle in (
            ("an unknown member", lambda text: text.replace("{", '{"note":1,', 1), "MAN-33 allows only generation and files"),
            ("a duplicate member", lambda text: text.replace("{", '{"generation":"",', 1), "is not strict JSON"),
            ("a file twice", lambda text: text.replace(first, f'{first}:"{digest}",{first}', 1), "is not strict JSON"),
            ("itself", lambda text: text.replace(first, f'"backup-index.json":"{digest}",{first}', 1), "no other file of the sealed set"),
            ("a file of the assembly", lambda text: text.replace(first, f'"independence.txt":"{digest}",{first}', 1),
             "no other file of the sealed set"),
            ("a path", lambda text: text.replace(first, f'"../descriptor.txt":"{digest}",{first}', 1),
             "lists the unsafe name"),
            ("a template's other spelling", lambda text: text.replace('"node-0.toml"', '"node-00.toml"', 1),
             "no other file of the sealed set")):
        says(edited(edit), 1, needle, f"backup verify took an index with {what}")

    def sixth(copy):
        shutil.copyfile(copy / "node-4.toml", copy / "node-5.toml")
    says(desk.verify(sixth, ["node-5.toml"]), 1, "the manifest has 5 members", "backup verify took a sixth template")


def templates(desk):
    """Every text but the one the ceremony writes is refused, though its hash is in the index."""
    text = (desk.sealed / "node-0.toml").read_text()
    canonical = "it is not the canonical template of this manifest for this member (WIR-15)"
    hold = next(line for line in text.splitlines() if line.startswith("hold_secs = "))
    version = "policy_version = 1\n"
    escape = next(line for line in text.splitlines() if line.startswith("escape_descriptor = "))
    cases = {
        "empty": ("", ""), "CRLF": (text.replace("\n", "\r\n"), ""), "byte-order mark": ("\ufeff" + text, ""),
        "no final LF": (text[:-1], canonical), "comment": (text + "# note\n", canonical),
        "empty line": (text.replace(version, version + "\n"), canonical),
        "spacing": (text.replace(version, "policy_version=1\n"), canonical),
        "hexadecimal": (text.replace(version, "policy_version = 0x1\n"), ""),
        "underscore": (text.replace(hold, hold[:-1] + "_" + hold[-1]), ""),
        "literal string": (text.replace(escape, escape.replace('"', "'")), ""),
        "order": (text.replace(version, "").replace(escape + "\n", escape + "\n" + version), canonical),
        "extra key": (text.replace(version, version + "note = 1\n"), ""),
        "another member's": ((desk.sealed / "node-1.toml").read_text(), canonical),
        "unsigned": ((desk.sealed.parent / "node-0.unsigned.toml").read_text(), canonical),
        "secret": (text.replace("REPLACE-ON-THE-GUARDIAN:base64-of-rpcuser:rpcpassword", "dTpw"), ""),
        "timing": (text.replace(hold, "hold_secs = 999999999"), "hold must be shorter than maximum commitment age"),
        "backend name": (text.replace('rpc_addr = "127.0.0.1:', 'rpc_addr = "localhost:'),
                         "invalid chain backend RPC socket address"),
        "integer": (text.replace(hold, f"hold_secs = {2**53}"), ""),
    }
    for what, (changed, needle) in cases.items():
        insist(changed != text, f"the template case {what} changes nothing")
        result = desk.verify(lambda copy: (copy / "node-0.toml").write_bytes(changed.encode()), ["node-0.toml"])
        says(result, 1, "node-0.toml: ", f"backup verify took a template with this change: {what}")
        insist(needle in result.stderr.decode(), f"the template case {what} was refused for another reason: {result.stderr!r}")


def local_values(desk):
    """Assembly and the seal both run the guardian's checks on the values the manifest does not hold."""
    policy = lambda **values: lambda spec: spec | {"policy": spec["policy"] | values}
    backend = lambda value: lambda spec: spec | {"guardians": [
        *spec["guardians"][:-1], spec["guardians"][-1] | {"chain_backend": value}]}
    session = lambda endpoint, *key: lambda spec: spec | {"escape_operator": {"endpoint": endpoint, "recipient": 7} | (
        {"tls_pubkey_hex": key[0]} if key else {})}
    age = desk.spec["policy"]["max_commitment_age_secs"]
    refused = "invalid chain backend RPC socket address"
    tls, tls_key = "escape operator tls_pubkey_hex is 64 lowercase hex characters, required off loopback only", "3c" * 32
    remote = "escape-wallet.example:9100"
    cases = [(policy(combine_slack_secs=19), "combine slack must be at least 20 seconds"),
             (policy(hold_secs=age), "hold must be shorter than maximum commitment age"),
             (policy(delivery_horizon_secs=0), "delivery horizon must be positive"),
             (policy(duress_delay_secs=0), "duress delay must be at least one second"),
             (policy(duress_delay_secs=age + 1), "duress delay exceeds maximum commitment age")]
    cases += [(backend(value), refused) for value in (
        "localhost:8332", "127.0.0.1:0", "127.0.0.1:65536", "127.0.0.1:08332", "127.0.0.01:8332", "127.0.0.1",
        "[FD00::9]:8332", "[fd00:0::9]:8332", "[fe80::1%eth0]:8332", "[::ffff:7f00:1]:8332", "fd00::9:8332", "")]
    cases += [(session(remote), tls), (session("127.0.0.1:9100", tls_key), tls), (session(remote, tls_key.upper()), tls),
              (session(remote, tls_key[2:]), tls), (session(remote, tls_key + "00"), tls), (session(remote, ""), tls),
              (session("127.0.0.2:9100"), "escape operator endpoint must be 127.0.0.1 or a routable host"),
              (lambda spec: spec | {"hot_allowlist": [*spec["hot_allowlist"], spec["escape_descriptor"]]},
               "hot_allowlist holds the escape descriptor")]
    for edit, needle in cases:
        out, made = desk.assemble(edit(desk.spec))
        says(made, 1, needle, "assembly took a refused value")
        insist(not out.exists(), "a refused assembly left its folder")
        folder, sealed = desk.assembly(edit)
        says(sealed, 1, needle, "the seal took a refused value")
        insist(not (folder / "sealed").exists(), "a refused seal left its set")
    for edit, line in ((backend("[::ffff:192.0.2.5]:65535"), 'rpc_addr = "[::ffff:192.0.2.5]:65535"\n'),
                       (session(remote, tls_key), f'tls_pubkey_hex = "{tls_key}"\n'),
                       (session("127.0.0.1:9100"), 'endpoint = "127.0.0.1:9100"\n')):
        folder, sealed = desk.assembly(edit)
        says(sealed, 0, "sealed", "the seal refused a valid value")
        insist(line in (folder / "sealed" / "node-4.toml").read_text(), f"the sealed template lacks {line!r}")
    # MAN-27: each wait is six hours where the input leaves it out, whatever the other one says.
    for given in ({}, {"duress_delay_secs": 3600}, {"hold_secs": 86400}):
        waits = {"hold_secs": 21600, "duress_delay_secs": 21600} | given
        rest = {name: value for name, value in desk.spec["policy"].items() if name not in waits}
        rest["max_commitment_age_secs"] = waits["hold_secs"] + 180
        out, made = desk.assemble(desk.spec | {"policy": rest | given})
        says(made, 0, "assembled", "an input without a wait was refused")
        folder, sealed = desk.assembly(lambda spec: spec | {"policy": rest | given})
        says(sealed, 0, "sealed", "the seal refused an input without a wait")
        members = range(len(desk.spec["guardians"]))
        for path in (*(out / f"node-{i}.unsigned.toml" for i in members), *(folder / "sealed" / f"node-{i}.toml" for i in members)):
            text = path.read_text()
            insist(all(f"\n{name} = {value}\n" in text for name, value in waits.items()),
                   f"a left-out wait is not six hours: {given}")
        says(made, 0, f"hold_secs {waits['hold_secs']} (", "the assembly did not show the Hold")
        says(made, 0, f"duress_delay_secs {waits['duress_delay_secs']} (", "the assembly did not show the delay")
    rest["max_commitment_age_secs"] = 21779
    says(desk.assemble(desk.spec | {"policy": rest})[1], 1, "hold and combine slack exceed maximum commitment age",
         "a Hold of six hours passed a shorter commitment age")
    # WIR-1: the largest integer, and one more, in the ceremony input.
    for value, code, needle in ((SAFE, 0, "manifest_hash"), (SAFE + 1, 1, "is not strict JSON")):
        says(desk.assemble(policy(hot_window_secs=value)(desk.spec))[1], code, needle, f"assembly with the integer {value}")


def older_sets(desk):
    """OPR-12: the limits of `WIR-1`, `MAN-33` and `MAN-39` and the refusal of a repeated channel key close
    no recovery of a set sealed before them.
    `recover` reads such a set and stops only for want of a Bitcoin Core. `status` and `balance` stand for the
    other commands, which refuse it."""
    for name, needle in (("integer-hot-window-secs", "unsafe-integer"), ("integer-max-msg-bytes", "unsafe-integer"),
                         ("destination-nested-33", "too-deep"), ("node-channel-repeated", "channel-repeated:1")):
        folder = desk.fresh(TESTS / "reader_sets" / name)
        manifest = json.loads((folder / "manifest.json").read_text())
        backup = json.dumps({key: manifest[key] for key in ("vault_descriptor", "network")})
        (folder / "descriptor-backup.json").write_text(backup.ljust(16385))
        packet = desk.root / f"{name}.psbt"
        for command in (("plan", "--to", "bc1qabsent", "--fee", "1000", "--out", packet), ("finalize", "--psbt", packet, "--out", packet)):
            says(desk.run("recover", command[0], "--sealed", folder, *command[1:]), 2, "--core-auth is required",
                 f"recover refused an older set: {command[0]} on {name}")
        says(desk.run("status", "--sealed", folder), 1, needle, f"status took the older set {name}")
        says(desk.run("balance", "--sealed", folder, "--core", "127.0.0.1:1", "--core-auth", packet), 1, needle,
             f"balance took the older set {name}")
