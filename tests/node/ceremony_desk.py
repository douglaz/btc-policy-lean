"""`ceremony assemble` and `ceremony seal` on the coordinator's desk, after one real ceremony.

`MAN-32`: the seal stages under a directory of its own invocation, never adopts a staging directory
it finds, leaves none behind and refuses an existing `sealed/`. `MAN-40`: a parent writable by group
or other is refused before anything is written. `WIR-14`: `read_auth` is a boolean, refused under
the loopback form (`MAN-46`), and the optional `pin_attempt_budget` is written whole and identically
into every template (`MAN-35`), with `MAN-23`'s default for each omitted key. The default block is
the one every kit node starts with.

`OPS-23`: the sealed `descriptor-backup.json` holds exactly `vault_descriptor` and `network`, and
`backup verify` and `recover` refuse one that names the descriptor `descriptor`.

`MAN-27`: a ceremony input member of the wrong type, a `listen_addr` no listener could bind
(`MAN-45`) or a recipient over 32 bits (`MAN-42`) is refused, and a refused assembly leaves no folder.

`backup challenge --escape-out` and `backup verify --escape-proof` (`OPR-92`): any two of the three escape keys prove
themselves with signatures alone, and one key, a wrong signature or a challenge with any change prove nothing.

`test-sign` (`OPR-30`) on the vault's backup challenges: the group is validated and displayed before
the key is opened, a key of the wrong role is refused, and one bad member leaves every file as it
was. The Spend, Refresh and Recovery groups it signs run in the regtest drill."""

import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ceremony as c
import ceremony_files
import journey as j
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
    """The line on standard input confirms an assembly, and no other command here reads it."""
    return subprocess.run([str(a) for a in (operator, *args)], cwd=cwd, env={}, input=b"yes\n", capture_output=True,
                          timeout=120, umask=umask)


def refused(operator, args, what, needle, cwd):
    """`what` names the refusal that did not happen."""
    result = operate(operator, args, cwd)
    insist(result.returncode == 1 and needle in result.stderr.decode(),
           f"{what}: exit {result.returncode}, {result.stderr.decode()[:300]!r}")


def check(root, node, operator, inventory):
    (root / "vault").mkdir(mode=0o700)
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode()}
    vault = k.ceremony(root / "vault", node, operator, inventory, ports=l.available_ports(5),
                       backends=["127.0.0.1:8332"] * 5, secrets_for=lambda _: auth, escape_keys=3,
                       escape_form=k.locked_multisig)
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
    # Nor is a folder of another user, whose owner can change its mode: `/` is root's and nobody else's to write.
    for args in (["assemble", "--spec", budget / "ceremony.json", "--out", "/btc-policy-ceremony"], ["seal", "--assembly", "/"]):
        refused(operator, ["ceremony", *args, "--allow-shared-parent"], f"{args[0]} took a folder of another user",
                "/ belongs to another user", root)
    refused_inputs(root, operator, spec)
    descriptor_backup(root, operator, vault)
    irregular_backup(root, operator, vault)
    escape_proof(root, operator, vault)
    repeated_escape_key(root, node, operator, inventory)
    cold_proof(root, operator, vault)
    test_sign(root, operator, vault)
    ceremony_files.check(root, operator, vault)
    print("ceremony desk: per-invocation staging, shared-parent refusal, the ceremony input's refusals and budget, "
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
    refused(operator, ["recover", "finalize", *sealed, "--psbt", packet, "--out", packet],
            "recover finalize took a descriptor backup without vault_descriptor", needle, root)
    insist(not packet.exists(), "recover plan wrote a packet from a refused descriptor backup")


def refused_inputs(root, operator, spec):
    """Each input is refused with its reason before the assembly folder exists, and the nearest valid
    one is assembled: a `listen_addr` its guardian can bind, the largest recipient, `--out folder/`."""
    desk = root / "inputs"
    desk.mkdir(mode=0o700)
    guardians = spec["guardians"]
    routable = [guardian | {"endpoints": [f"10.25.0.{index}:19001"]} for index, guardian in enumerate(guardians, 1)]

    def assemble(edit, out="assembly"):
        (desk / "ceremony.json").write_text(c.dump(spec | edit))
        return operate(operator, ["ceremony", "assemble", "--spec", "ceremony.json", "--out", out], desk)

    def listening(addr, members=routable):
        return {"guardians": [members[0] | {"listen_addr": addr}, *members[1:]]}

    session = lambda recipient, **more: {"escape_operator": {"endpoint": "127.0.0.1:9000", "recipient": recipient} | more}
    bind = "must be 0.0.0.0, [::] or a routable IP literal, with the first endpoint's port"
    cases = [(listening("0.0.0.0:19001", guardians), "listen_addr needs routable endpoints")]
    cases += [(listening(addr), bind) for addr in ("0.0.0.0:19002", "127.0.0.1:19001", "[::1]:19001", "0.0.0.0", "",
                                                  "node0.vault.test:19001", "[0:0::0]:19001")]
    cases += [(listening(value), "listen_addr must be text") for value in (True, 19001, None)]
    cases += [(session(2**32), "recipient must be 0 to 4294967295"), (session(2**53 - 1), "recipient must be 0 to"),
              (session(1, tls_pubkey_hex=0), "tls_pubkey_hex must be text")]
    cases += [({"policy": spec["policy"] | {name: value}}, f"policy {name} must be a whole number")
              for name, value in (("delivery_horizon_secs", "x"), ("combine_slack_secs", True), ("duress_delay_secs", -1),
                                  ("epsilon_secs", None), ("hold_secs", "x"))]
    # The last guardian's address is text no configuration file can state.
    cases += [({"guardians": [*guardians[:-1], guardians[-1] | {"chain_backend": "a\x7fb"}]}, "refusing to write node-4")]
    for edit, needle in cases:
        result = assemble(edit)
        insist(result.returncode == 1 and needle in result.stderr.decode(),
               f"a ceremony input was not refused with {needle!r}: exit {result.returncode}, {result.stderr[:300]!r}")
        insist(needle != bind or result.stderr.decode().startswith(f"refused: listen_addr {bind}"),
               f"a refusal repeats its input: {result.stderr[:300]!r}")
        insist(not (desk / "assembly").exists(), f"an assembly refused with {needle!r} left its folder")

    # A folder path so long that one artifact's name does not fit: the write fails after the first.
    deep = "./" * ((4095 - len("assembly/manifest-hash.txt")) // 2) + "assembly"
    insist(b"cannot write" in assemble({}, deep).stderr and not (desk / "assembly").exists(),
           "an assembly that failed midway left its folder")

    for edit, line in ((listening("0.0.0.0:19001"), 'listen_addr = "0.0.0.0:19001"\n'),
                       (listening("[::]:19001"), 'listen_addr = "[::]:19001"\n'),
                       (session(2**32 - 1), "recipient = 4294967295\n")):
        made = assemble(edit, "assembly/")
        insist(made.returncode == 0 and line in (desk / "assembly" / "node-0.unsigned.toml").read_text(),
               f"assembly into a folder named with a slash, stating {line!r}: {made.stderr[:300]!r}")
        shutil.rmtree(desk / "assembly")


def irregular_backup(root, operator, vault):
    """`backup verify` refuses a file of the set that is a named pipe, a link or a folder, and does not
    wait for a pipe's writer."""
    for name in ("backup-index.json", "manifest.json", "descriptor-backup.json", "node-0.toml"):
        for kind, make in (("pipe", os.mkfifo), ("link", lambda path, name=name: path.symlink_to(vault.sealed / name)),
                           ("folder", Path.mkdir)):
            copy = root / f"irregular-{name}-{kind}"
            shutil.copytree(vault.sealed, copy)
            (copy / name).unlink()
            make(copy / name)
            try:
                result = subprocess.run([operator, "backup", "verify", copy], cwd=root, env={}, capture_output=True, timeout=10)
            except subprocess.TimeoutExpired:
                raise ValueError(f"backup verify waited on a {kind} in place of {name}")
            insist(result.returncode == 1 and f"{name}: not a regular file" in result.stderr.decode(),
                   f"backup verify took a {kind} in place of {name}: exit {result.returncode}, {result.stderr[:300]!r}")


def challenge_digest(tx, script, amount=1000):
    """What a key signs of a challenge whose input states this `amount` (BIP-143)."""
    once = lambda data: c.sha256(c.sha256(data))
    return once(b"\2\0\0\0" + once(tx[5:41]) + once(tx[42:46]) + tx[5:41] + l.compact(len(script)) + script
                + amount.to_bytes(8, "little") + tx[42:46] + once(tx[47:90]) + tx[90:] + b"\1\0\0\0")


def cold_proof(root, operator, vault):
    """`OPR-92`: two recovery keys prove themselves over the 1 000 sats of a challenge and over no other amount, even
    when the file states that amount."""
    path = root / "cold-proof.psbt"
    k.run([operator, "backup", "challenge", "--sealed", vault.sealed, "--out", path], cwd=root)
    top, (row,), outputs = j.psbt_maps(path.read_text())
    for amount, expect in ((1001, 1), (1000, 3)):
        digest = challenge_digest(top[b"\0"], row[b"\5"], amount)
        signed = {b"\2" + c.public(key): l.low_s(key, digest) + b"\1" for key in vault.recovery[:2]}
        stated = {b"\1": amount.to_bytes(8, "little") + row[b"\1"][8:]}
        path.write_text(j.psbt_text(top, [row | stated | signed], outputs))
        k.run([operator, "backup", "verify", vault.sealed, "--cold-proof", path], cwd=root, expect=expect)


def repeated_escape_key(root, node, operator, inventory):
    """`OPR-92` for a descriptor that names one key twice: the challenge has each field once, and the key that one
    condition needs proves itself alone."""
    folder = root / "repeated"
    folder.mkdir(mode=0o700)
    form = lambda keys: c.checksum(f"wsh(or_i(and_v(v:multi(2,{','.join(keys)}),older(2016)),and_v(v:pk({keys[0]}),older(52560))))")
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16)).decode()}
    vault = k.ceremony(folder, node, operator, inventory, ports=l.available_ports(5), backends=["127.0.0.1:8332"] * 5,
                       secrets_for=lambda _: auth, escape_keys=3, escape_form=form)
    with vault:
        pass
    path = root / "repeated.psbt"
    made = [operator, "backup", "challenge", "--sealed", vault.sealed, "--out", root / "repeated-cold.psbt", "--escape-out", path]
    k.run(made, cwd=root)
    k.run(made, cwd=root, expect=1)
    raw = base64.b64decode(path.read_text())
    tx, tail, fields = raw[8:102], raw[103:], []
    while tail[0]:
        end = 1 + tail[0]
        value = end + 1
        fields.append((tail[1:end], tail[value:value + tail[end]]))
        tail = tail[value + tail[end]:]
    names = [name for name, _ in fields]
    insist(len(set(names)) == len(names) and sum(name[0] == 6 for name in names) == 3,
           "an escape challenge has a field twice, or not one for each key")
    digest, index = challenge_digest(tx, dict(fields)[b"\5"]), int.from_bytes(tx[5:37][::-1][:4], "big") % (
        vault.manifest["max_derivation_index"] + 1)
    for place, expect in ((1, 1), (0, 3)):
        key = vault.destinations[place]
        name, value = b"\2" + key.points[index + 1], l.low_s(key.scalars[index + 1], digest) + b"\1"
        path.write_text(base64.b64encode(raw[:103] + bytes([len(name)]) + name + bytes([len(value)]) + value + raw[103:]).decode())
        k.run([operator, "backup", "verify", vault.sealed, "--escape-proof", path], cwd=root, expect=expect)


def escape_proof(root, operator, vault):
    """`OPR-92` for a wallet of any two of three keys with a lock. The challenge is taken apart and signed here."""
    desk, keys = root / "escape-proof", vault.destinations[:3]
    desk.mkdir(mode=0o700)
    one = k.run([operator, "backup", "challenge", "--sealed", vault.sealed, "--out", desk / "one", "--escape-out", desk / "one"],
                cwd=desk, expect=2)
    insist(b"name one file" in one.stderr and not (desk / "one").exists(), f"two challenges went to one file: {one}")
    for age in ("0", str(2**64)):
        k.run([operator, "backup", "verify", vault.sealed, "--max-age-secs", age], cwd=desk, expect=2)
    path, bound = desk / "escape.psbt", vault.manifest["max_derivation_index"] + 1
    k.run([operator, "backup", "challenge", "--sealed", vault.sealed, "--out", desk / "cold.psbt", "--escape-out", path], cwd=desk)
    raw = base64.b64decode(path.read_text())
    insist(raw[:8] == b"psbt\xff\x01\x00" + bytes([94]), "the escape challenge is not one input and one P2WSH output")
    tx, tail = raw[8:102], raw[102:]
    txid, lock_time = tx[5:37], tx[90:]
    index = int.from_bytes(txid[::-1][:4], "big") % bound
    script = (b"\x52" + b"".join(b"\x21" + key.points[index + 1] for key in keys) + b"\x53\xaf" + b"\x02\xe0\x07\xb2")
    pays = b"\x22\x00\x20" + c.sha256(script)
    insist(tx == b"\2\0\0\0\1" + txid + bytes(4) + b"\0" + (2016).to_bytes(4, "little") + b"\1" + (546).to_bytes(8, "little") + pays
           + lock_time, f"the escape challenge is another transaction: {tx.hex()}")
    digest = challenge_digest(tx, script)
    row = lambda key, value: bytes([len(key)]) + key + bytes([len(value)]) + value
    for key in keys:
        insist(row(b"\x06" + key.points[index + 1], bytes.fromhex(key.fingerprint) + index.to_bytes(4, "little")) in tail,
               "an escape key has no derivation field")

    def signed(*signers, over=digest, tx=tx, tail=tail):
        rows = b"".join(row(b"\x02" + point, l.low_s(scalar, over) + b"\1") for point, scalar in signers)
        insist(tail[:1] == b"\0", "the global map holds more than the transaction")
        return b"psbt\xff\x01\x00" + bytes([94]) + tx + b"\0" + rows + tail[1:]

    pairs = [(key.points[index + 1], key.scalars[index + 1]) for key in keys]
    stranger = (keys[1].points[0], keys[1].scalars[0])
    short = "they cannot spend from the escape wallet"
    other = "not an escape challenge of this vault"
    for what, packet, reason in (
            ("nobody signed", signed(), short), ("one key signed", signed(pairs[1]), short),
            ("a key outside the script signed", signed(pairs[0], stranger), short),
            ("the keys signed something else", signed(*pairs[:2], over=c.sha256(b"else")), short),
            ("the output is larger", signed(*pairs[:2], tx=tx.replace((546).to_bytes(8, "little"), (547).to_bytes(8, "little"))), other),
            ("the sequence is smaller", signed(*pairs[:2], tx=tx[:42] + (1).to_bytes(4, "little") + tx[46:]), other),
            ("the payee is another", signed(*pairs[:2], tx=tx[:58] + c.sha256(b"payee") + tx[90:]), other),
            ("the coin states another amount", signed(*pairs[:2], tail=tail.replace((1000).to_bytes(8, "little"), (1001).to_bytes(8, "little"))),
             "its input states another coin"),
            ("the input has a scriptSig", b"psbt\xff\x01\x00" + bytes([95]) + tx[:41] + b"\1\0" + signed(*pairs[:2])[8 + 42:],
             "is not a PSBT"),
            ("keys 0 and 1 signed", signed(*pairs[:2]), None), ("keys 0 and 2 signed", signed(pairs[2], pairs[0]), None),
            ("keys 1 and 2 signed", signed(*pairs[1:]), None)):
        path.write_text(base64.b64encode(packet).decode() + "\n")
        result = subprocess.run([operator, "backup", "verify", vault.sealed, "--escape-proof", path], cwd=desk, env={},
                                capture_output=True, timeout=60)
        said = (result.stderr if reason else result.stdout).decode()
        insist(result.returncode == (1 if reason else 3) and (reason or "together they can spend") in said,
               f"backup verify --escape-proof when {what}: exit {result.returncode}, {said[-300:]}")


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
