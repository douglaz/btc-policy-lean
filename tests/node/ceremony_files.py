"""The public setup set and offline rejection of altered artifacts."""

import json
from pathlib import Path
import shutil
import subprocess

import ceremony as c

TESTS = Path(__file__).resolve().parents[1]
LIMITS = {"manifest.json": 131072, "configuration.toml": 262144, "descriptor.txt": 16384,
          "descriptor-backup.json": 16384, "backup-index.json": 16384,
          "wallet-id.txt": 256, "manifest-hash.txt": 256, "coordinator-auth.pubkey": 256}


class Desk:
    def __init__(self, root, operator, vault):
        self.root, self.operator, self.sealed = root / "files", operator, vault.sealed
        self.root.mkdir()
        self.number = 0

    def fresh(self, from_path=None):
        self.number += 1
        path = self.root / str(self.number)
        if from_path:
            shutil.copytree(from_path, path)
        return path

    def run(self, *args):
        return subprocess.run([self.operator, *args], env={}, cwd=self.root, capture_output=True, timeout=10)


def says(result, code, needle, what):
    said = result.stderr if code in (1, 2) else result.stdout
    c.insist(result.returncode == code and needle.encode() in said,
             f"{what}: exit {result.returncode}, {said[-300:]!r}")


def reindex(folder, name):
    index_file = folder / "backup-index.json"
    index = json.loads(index_file.read_text())
    index["files"][name] = c.sha256((folder / name).read_bytes()).hex()
    index_file.write_text(c.dump(index))


def check(root, operator, vault):
    desk = Desk(root, operator, vault)
    index = json.loads((desk.sealed / "backup-index.json").read_text())
    c.insist(set(index) == {"generation", "files"} and set(index["files"]) == set(LIMITS) - {"backup-index.json"},
             "backup index does not name the exact files")
    modes = desk.fresh(desk.sealed)
    for path in modes.iterdir():
        path.chmod(0o644)
    says(desk.run("backup", "verify", modes), 3, "backup: INCOMPLETE", "backup refused a readable public copy")
    for name, limit in LIMITS.items():
        for size in (limit, limit + 1):
            copy = desk.fresh(desk.sealed)
            path = copy / name
            path.write_bytes(path.read_bytes().ljust(size))
            if name != "backup-index.json":
                reindex(copy, name)
            result = desk.run("backup", "verify", copy)
            if size > limit:
                says(result, 1, f"{name}: larger than the {limit} bytes", f"oversize {name}")
            else:
                c.insist(b"larger than" not in result.stderr, f"{name} was refused at its limit")
    for name, edit, needle in (
            ("comment", lambda text: text + "# comment\n", "canonical"),
            ("space", lambda text: text.replace("hold_secs = ", "hold_secs= ", 1), "canonical"),
            ("secret", lambda text: text + '\n[chain_backend]\nauth = "synthetic credential"\n', "unknown TOML table"),
            ("timing", lambda text: text.replace("duress_delay_secs = 1", "duress_delay_secs = 0", 1), "at least one second"),
            ("another endorsement", lambda text: __import__("re").sub(r'channel_endorsement = "[^"]+"', 'channel_endorsement = ""', text, count=1), "sealed public manifest refused")):
        copy = desk.fresh(desk.sealed)
        path = copy / "configuration.toml"
        path.write_text(edit(path.read_text()))
        reindex(copy, path.name)
        says(desk.run("backup", "verify", copy), 1, needle, f"backup took the {name} configuration")
    for member in ("first", "node-9.toml"):
        copy = desk.fresh(desk.sealed)
        idx = copy / "backup-index.json"
        obj = json.loads(idx.read_text())
        if member == "first":
            obj[member] = "x"
            expected = "allows only generation and files"
        else:
            obj["files"][member] = "00" * 32
            expected = "no other file of the sealed set"
        idx.write_text(c.dump(obj))
        says(desk.run("backup", "verify", copy), 1, expected, "backup index was not closed")
    older_sets(desk)
    print("Configuration sizing, canonical bytes, backup index and cold compatibility passed")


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
