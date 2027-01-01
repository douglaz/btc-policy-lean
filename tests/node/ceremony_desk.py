"""Backup proofs and public artifact checks on a vault made by setup."""

import base64
import json
import os
import re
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

def operate(operator, args, cwd, *, umask=-1):
    return subprocess.run([operator, *map(str, args)], cwd=cwd, env={}, capture_output=True, timeout=60, umask=umask)


def refused(operator, args, what, needle, cwd):
    result = operate(operator, args, cwd)
    insist(result.returncode == 1 and needle.encode() in result.stderr, what)


def check(root, node, operator, inventory):
    (root / "vault").mkdir(mode=0o700)
    vault = k.ceremony(root / "vault", node, operator, inventory, ports=l.available_ports(5),
                       backends=["127.0.0.1:8332"] * 5, escape_keys=3, escape_form=k.locked_multisig)
    with vault:
        pass
    descriptor_backup(root, operator, vault)
    irregular_backup(root, operator, vault)
    escape_proof(root, operator, vault)
    repeated_escape_key(root, node, operator, inventory)
    cold_proof(root, operator, vault)
    test_sign(root, operator, vault)
    ceremony_files.check(root, operator, vault)
    print("Offline backup and test-sign checks passed")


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


def irregular_backup(root, operator, vault):
    """`backup verify` refuses a file of the set that is a named pipe, a link or a folder, and does not
    wait for a pipe's writer."""
    for name in ("backup-index.json", "manifest.json", "descriptor-backup.json", "configuration.toml"):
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
    made = k.run([operator, "backup", "challenge", "--sealed", vault.sealed, "--out", path], cwd=root)
    challenge_id = re.search(rb"^challenge ([0-9a-f]{64}) ", made.stdout)
    insist(challenge_id is not None, "backup did not identify the cold challenge")
    top, (row,), outputs = j.psbt_maps(path.read_text())
    for amount, expect in ((1001, 1), (1000, 3)):
        digest = challenge_digest(top[b"\0"], row[b"\5"], amount)
        signed = {b"\2" + c.public(key): l.low_s(key, digest) + b"\1" for key in vault.recovery[:2]}
        stated = {b"\1": amount.to_bytes(8, "little") + row[b"\1"][8:]}
        fields = row | stated | signed
        if expect == 3:
            del fields[b"\5"]
        path.write_text(j.psbt_text(top, [fields], outputs))
        checked = k.run([operator, "backup", "verify", vault.sealed, "--cold-proof", path], cwd=root, expect=expect)
        if expect == 3:
            proof_id = re.search(rb"cold proof transaction id ([0-9a-f]{64})", checked.stdout)
            insist(proof_id is not None and proof_id[1] == challenge_id[1], "cold proof transaction id differs from its challenge")


def repeated_escape_key(root, node, operator, inventory):
    """`OPR-92` for a descriptor that names one key twice: the challenge has each field once, and the key that one
    condition needs proves itself alone."""
    folder = root / "repeated"
    folder.mkdir(mode=0o700)
    form = lambda keys: c.checksum(f"wsh(or_i(and_v(v:multi(2,{','.join(keys)}),older(2016)),and_v(v:pk({keys[0]}),older(52560))))")
    auth = {"auth": base64.b64encode(b"fixture:" + c.secret(inventory, 16).hex().encode()).decode()}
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
    made = k.run([operator, "backup", "challenge", "--sealed", vault.sealed, "--out", desk / "cold.psbt",
                  "--escape-out", path], cwd=desk)
    challenge_id = re.search(rb"escape challenge ([0-9a-f]{64})", made.stdout)[1]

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
            ("witness script omitted", signed(*pairs[:2], tail=tail.replace(row(b"\x05", script), b"")), None),
            ("wrong witness script", signed(*pairs[:2], tail=tail.replace(row(b"\x05", script), row(b"\x05", script + b"\0"))),
             "another coin or script"),
            ("keys 0 and 1 signed", signed(*pairs[:2]), None), ("keys 0 and 2 signed", signed(pairs[2], pairs[0]), None),
            ("keys 1 and 2 signed", signed(*pairs[1:]), None)):
        path.write_text(base64.b64encode(packet).decode() + "\n")
        result = subprocess.run([operator, "backup", "verify", vault.sealed, "--escape-proof", path], cwd=desk, env={},
                                capture_output=True, timeout=60)
        said = (result.stderr if reason else result.stdout).decode()
        insist(result.returncode == (1 if reason else 3) and (reason or "together they can spend") in said,
               f"backup verify --escape-proof when {what}: exit {result.returncode}, {said[-300:]}")
        if reason is None:
            proof_id = re.search(r"escape proof transaction id ([0-9a-f]{64})", said)
            insist(proof_id is not None and proof_id[1].encode() == challenge_id, "escape proof transaction id differs from its challenge")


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
