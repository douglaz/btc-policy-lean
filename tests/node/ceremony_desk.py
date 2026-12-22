"""`ceremony assemble` and `ceremony seal` on the coordinator's desk, after one real ceremony.

`MAN-32`: the seal stages under a directory of its own invocation, never adopts a staging directory
it finds, leaves none behind and refuses an existing `sealed/`. `MAN-40`: a parent writable by group
or other is refused before anything is written. `WIR-14`: `read_auth` is a boolean, refused under
the loopback form (`MAN-46`), and the optional `pin_attempt_budget` is written whole and identically
into every template (`MAN-35`), with `MAN-23`'s default for each omitted key. The default block is
the one every kit node starts with.

`OPS-23`: the sealed `descriptor-backup.json` holds exactly `vault_descriptor` and `network`, and
`backup verify` and `recover` refuse one that names the descriptor `descriptor`.

`test-sign` (`OPR-30`) on the vault's backup challenges: the group is validated and displayed before
the key is opened, a key of the wrong role is refused, and one bad member leaves every file as it
was. The Spend, Refresh and Recovery groups it signs run in the regtest drill."""

import base64
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import kit as k
import lifecycle as l
from ceremony import insist

DEFAULT_BUDGET = "[pin_attempt_budget]\nmax_attempts = 5\nwindow_secs = 3600\nbackoff_schedule = [0]\nlockout_secs = 900\n"


def budget_blocks(folder, pattern):
    blocks = set()
    for path in sorted(folder.glob(pattern)):
        text = path.read_text()
        start = text.index("[pin_attempt_budget]\n")
        end = text.find("\n[", start + 1)
        blocks.add((text[start:end] if end >= 0 else text[start:]).rstrip("\n") + "\n")
    return blocks


def staging(folder):
    return sorted(path.name for path in folder.iterdir() if path.name.startswith(".sealed-staging-")
                  or path.name == "sealed.partial")


def fresh_assembly(source, target):
    """A copy of the assembly folder as it stood before the seal: no `sealed/`."""
    shutil.copytree(source, target, ignore=lambda folder, names: ["sealed"] if Path(folder) == source else [])
    target.chmod(0o700)
    return target


def operate(operator, args, cwd, *, umask=-1):
    return subprocess.run([str(a) for a in (operator, *args)], cwd=cwd, env={}, capture_output=True, timeout=120,
                          umask=umask)


def refused(operator, args, what, needle, cwd):
    """`what` names the refusal that did not happen."""
    result = operate(operator, args, cwd)
    insist(result.returncode == 1 and needle in result.stderr.decode(),
           f"{what}: exit {result.returncode}, {result.stderr.decode()[:300]!r}")


def check(root, node, operator, inventory):
    (root / "vault").mkdir(mode=0o700)
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode()}
    vault = k.ceremony(root / "vault", node, operator, inventory, ports=l.available_ports(5),
                       backends=["127.0.0.1:8332"] * 5, secrets_for=lambda _: auth)
    with vault:
        pass
    assembly = vault.sealed.parent
    blocks = budget_blocks(vault.sealed, "node-*.toml")
    insist(blocks == {DEFAULT_BUDGET}, f"the default attempt budget block: {blocks}")
    insist(staging(assembly) == [], "the seal left a staging directory behind")
    spec = json.loads((assembly / "ceremony.json").read_text())

    # MAN-32: a staging directory found beside `sealed/` is never adopted, and the seal's own goes.
    again = fresh_assembly(assembly, root / "again")
    (again / ".sealed-staging-decoy").mkdir(mode=0o700)
    (again / ".sealed-staging-decoy" / "manifest.json").write_text("{}")
    beside = operate(operator, ["ceremony", "seal", "--assembly", again], root, umask=0)
    insist(beside.returncode == 0, "the seal refused beside a staging directory it did not make")
    insist(all(path.stat().st_mode & 0o022 == 0 for path in (again / "sealed").iterdir()),
           "the seal wrote a group- or other-writable artifact")
    insist(staging(again) == [".sealed-staging-decoy"]
           and (again / ".sealed-staging-decoy" / "manifest.json").read_text() == "{}",
           "the seal adopted, removed or left a staging directory")
    insist((again / "sealed" / "manifest-hash.txt").read_bytes() == (vault.sealed / "manifest-hash.txt").read_bytes(),
           "the second seal's set differs")
    refused(operator, ["ceremony", "seal", "--assembly", again], "an existing sealed/ was not refused", "exists already",
            root)
    insist(staging(again) == [".sealed-staging-decoy"], "a refused seal left a staging directory")
    symlink = fresh_assembly(assembly, root / "symlink")
    (symlink / "sealed").symlink_to("absent")
    refused(operator, ["ceremony", "seal", "--assembly", symlink], "a sealed symlink was not refused",
            "cannot publish", root)
    insist((symlink / "sealed").readlink() == Path("absent") and not staging(symlink),
           "seal changed the existing destination or left staging behind")

    # WIR-14 and MAN-35: the requested budget, defaults for the omitted keys, in every template.
    budget = root / "budget"
    budget.mkdir(mode=0o700)
    (budget / "ceremony.json").write_text(c.dump(spec | {"pin_attempt_budget": {"max_attempts": 7,
                                                                                 "backoff_schedule": [0, 30]}}))
    assembled = operate(operator, ["ceremony", "assemble", "--spec", budget / "ceremony.json",
                                   "--out", budget / "assembly"], budget, umask=0)
    insist(assembled.returncode == 0, f"assembly refused the requested budget: {assembled.stderr!r}")
    insist(all(path.stat().st_mode & 0o022 == 0 for path in (budget / "assembly").iterdir()),
           "the assembly wrote a group- or other-writable artifact")
    expected = {"[pin_attempt_budget]\nmax_attempts = 7\nwindow_secs = 3600\nbackoff_schedule = [0, 30]\n"
                "lockout_secs = 900\n"}
    insist(budget_blocks(budget / "assembly", "node-*.unsigned.toml") == expected, "the requested budget block")
    (budget / "bad.json").write_text(c.dump(spec | {"read_auth": "true"}))
    refused(operator, ["ceremony", "assemble", "--spec", budget / "bad.json", "--out", budget / "bad"],
            "a ceremony input whose read_auth is a string was not refused", "read_auth must be true or false", budget)
    (budget / "bad.json").write_text(c.dump(spec | {"read_auth": True}))
    refused(operator, ["ceremony", "assemble", "--spec", budget / "bad.json", "--out", budget / "bad"],
            "read_auth under the loopback form was not refused", "[read_auth] is refused on loopback", budget)
    for name, value, needle in (("read_auth", 1, "read_auth must be true or false"),
                                ("pin_attempt_budget", {"max_attempts": 0}, "max_attempts must be 1 to 1024"),
                                ("pin_attempt_budget", {"max_attempts": 1025}, "max_attempts must be 1 to 1024"),
                                ("pin_attempt_budget", {"window_secs": 0}, "window_secs must be at least 1"),
                                ("pin_attempt_budget", {"backoff_schedule": []}, "backoff_schedule must not be empty"),
                                ("pin_attempt_budget", {"lockout_secs": 0}, "lockout_secs must be at least 1"),
                                ("pin_attempt_budget", {"pins": 3}, "unknown member pins")):
        (budget / "bad.json").write_text(c.dump(spec | {name: value}))
        result = operate(operator, ["ceremony", "assemble", "--spec", budget / "bad.json", "--out", budget / "bad"],
                         budget)
        insist(result.returncode == 1 and needle in result.stderr.decode(),
               f"ceremony input {name} = {value!r} was not refused: {result.stderr.decode()[:300]!r}")
        insist(not (budget / "bad").exists(), "a refused ceremony input left an assembly folder")

    # MAN-40: a parent writable by group or other is refused before anything is written.
    shared = root / "shared"
    shared.mkdir(mode=0o700)
    shared.chmod(0o770)
    refused(operator, ["ceremony", "assemble", "--spec", budget / "ceremony.json", "--out", shared / "assembly"],
            "a group-writable assembly parent was not refused", "is writable by group or other", root)
    insist(not (shared / "assembly").exists(), "assemble wrote under a group-writable parent")
    open_assembly = fresh_assembly(assembly, root / "open")
    open_assembly.chmod(0o757)
    refused(operator, ["ceremony", "seal", "--assembly", open_assembly], "an other-writable assembly folder was not refused",
            "is writable by group or other", root)
    insist(staging(open_assembly) == [] and not (open_assembly / "sealed").exists(),
           "seal wrote into an other-writable assembly folder")
    insist(open_assembly.stat().st_mode & 0o777 == 0o757, "the ceremony changed an operator-made folder's mode")
    descriptor_backup(root, operator, vault)
    test_sign(root, operator, vault)
    print("ceremony desk: per-invocation staging, shared-parent refusal, the ceremony input's budget, "
          "the descriptor backup's members and test-sign's group check: PASS")


def descriptor_backup(root, operator, vault):
    """`OPS-23` and `WIR-43`: the seal writes `descriptor-backup.json` as exactly `vault_descriptor` and
    `network`. `backup verify`, `recover plan` and `recover finalize` refuse a copy that names the
    descriptor under the retired member `descriptor`, re-indexed so that only the member name differs,
    before any Bitcoin Core is contacted."""
    written = json.loads((vault.sealed / "descriptor-backup.json").read_text())
    insist(written == {"vault_descriptor": vault.manifest["vault_descriptor"], "network": "regtest"},
           f"the sealed descriptor backup is not vault_descriptor and network: {sorted(written)}")
    verified = operate(operator, ["backup", "verify", vault.sealed], root)
    insist(verified.returncode == 3 and
           b"ok: descriptor-backup.json names the vault_descriptor and network regtest\n" in verified.stdout,
           f"backup verify on the sealed set: exit {verified.returncode}, {verified.stderr.decode()[:300]!r}")
    copy = root / "retired-member"
    shutil.copytree(vault.sealed, copy)
    backup = copy / "descriptor-backup.json"
    backup.write_text(c.dump({"descriptor": written["vault_descriptor"], "network": written["network"]}))
    index = json.loads((copy / "backup-index.json").read_text())
    index["files"]["descriptor-backup.json"] = c.sha256(backup.read_bytes()).hex()
    (copy / "backup-index.json").write_text(json.dumps(index))
    needle = "descriptor-backup.json: it names the descriptor under the retired member descriptor"
    packet = root / "retired-member.psbt"
    sealed = ["--sealed", copy]
    refused(operator, ["backup", "verify", copy], "backup verify took a descriptor backup without vault_descriptor",
            needle, root)
    refused(operator, ["recover", "plan", *sealed, "--to", "bcrt1qabsent", "--fee", "1000", "--out", packet],
            "recover plan took a descriptor backup without vault_descriptor", needle, root)
    refused(operator, ["recover", "finalize", *sealed, "--psbt", packet],
            "recover finalize took a descriptor backup without vault_descriptor", needle, root)
    insist(not packet.exists(), "recover plan wrote a packet from a refused descriptor backup")


def tampered(path, target):
    """The challenge with its one output a satoshi larger: no longer the vault's challenge."""
    raw = base64.b64decode(path.read_text().strip())
    amount = (546).to_bytes(8, "little")
    insist(raw.count(amount) == 1, "the challenge's output amount is not where the test expects it")
    target.write_text(base64.b64encode(raw.replace(amount, (547).to_bytes(8, "little"))).decode() + "\n")


def test_sign(root, operator, vault):
    desk = root / "sign"
    desk.mkdir(mode=0o700)
    sealed = ("--sealed", vault.sealed)
    first, second, bad = desk / "first.psbt", desk / "second.psbt", desk / "bad.psbt"
    for path in (first, second):
        k.run([operator, "backup", "challenge", *sealed, "--out", path], cwd=desk)
    tampered(first, bad)
    c.write_private(desk / "user.key", vault.user.hex() + "\n")
    c.write_private(desk / "cold.key", vault.recovery[1].hex() + "\n")
    before = {path: path.read_bytes() for path in (first, second, bad)}

    def sign(key, *paths, expect):
        return k.run([operator, "test-sign", *sealed, "--key", key, *(part for path in paths for part in ("--psbt", path))],
                     cwd=desk, expect=expect)

    # No key file exists: the bad member is refused first, and a good group is shown before the key is read.
    result = sign(desk / "absent.key", first, bad, expect=1)
    insist(b"the group is refused before the key is opened" in result.stderr and b"absent.key" not in result.stderr,
           f"a bad group reached the key: {result.stderr!r}")
    result = sign(desk / "absent.key", first, second, expect=1)
    header = f"vault {vault.manifest['wallet_id']} authorization (caller hint; the sealed state is authority)\n"
    shown = f": backup challenge (its input is no coin): 454 sat fee, 0 sat leaving the vault, 1 input(s)\n"
    insist(result.stdout.decode().startswith(header) and result.stdout.decode().count(shown) == 2
           and b"absent.key" in result.stderr, f"the group was not shown before the key: {result.stdout!r}")
    # The right key and one bad member: nothing is rewritten.
    sign(desk / "cold.key", first, bad, expect=1)
    result = sign(desk / "user.key", first, second, expect=1)
    insist(b"the user key signs only a Spend or a Refresh" in result.stderr, f"user key on a challenge: {result.stderr!r}")
    insist(all(path.read_bytes() == data for path, data in before.items()), "a refused test-sign rewrote a PSBT")
    result = sign(desk / "cold.key", first, second, expect=0)
    insist(result.stdout.decode().startswith(header) and result.stdout.decode().count("\nsigned ") == 2
           and first.read_bytes() != before[first] and second.read_bytes() != before[second],
           f"the recovery key did not sign both challenges: {result.stdout!r}")
