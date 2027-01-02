"""Compare validator library and executable with the recorded expectations."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from dataclasses import dataclass
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "tests/validator_cases"
LIB = ROOT / ".lake/build/bin/validatorCases"
EXE = ROOT / ".lake/build/bin/btc-policy-verify"
VERIFY_HELP = b"Usage: btc-policy-verify verify <artifact-dir>\n"
VALIDATE_HELP = b"Usage: btc-policy-verify validate <artifact-dir> <request-file>\n"
USAGE = VERIFY_HELP + VALIDATE_HELP
SIZE_CAP = 96 * 1024 * 1024
SEED = "refresh-one-input"


@dataclass(frozen=True)
class RequestCase:
    vault: Path
    request: Path
    display: bytes
    digests: bytes
    refusal: bytes
    rule: str | None
    explanation: bytes

    @property
    def cli(self):
        return ["validate", self.vault, self.request]


def request_case(name, expected, fixtures, vaults, scratch):
    request = fixtures / "requests" / f"{name}.json"
    vault = vaults / expected["vault"]
    special = expected.get("special")
    if special:
        directory = scratch / name
        directory.mkdir()
        request = directory / "request.json"
        seed = fixtures / f"requests/{SEED}.json"
        if special in {"cap", "cap-plus-one"}:
            data = seed.read_bytes()
            target = SIZE_CAP + (special == "cap-plus-one")
            padding = b" " * (1024 * 1024)
            with request.open("wb") as file:
                file.write(data)
                full, remainder = divmod(target - len(data), len(padding))
                for _ in range(full):
                    file.write(padding)
                file.write(padding[:remainder])
        elif special == "directory":
            request.mkdir()
        elif special == "symlink":
            request.symlink_to(seed)
        elif special == "inaccessible":
            request.symlink_to(request.name)
        elif special == "missing-vault":
            vault = directory / "vault"
            vault.mkdir()
        elif special != "missing":
            raise ValueError(f"unknown request case kind: {special}")
    explanation = expected.get("explanation", "")
    if expected.get("refusal") and (not explanation or "\n" in explanation or "\r" in explanation):
        raise ValueError(f"{name}: missing or invalid refusal explanation")
    return RequestCase(vault, request, expected.get("display", "").encode("ascii"),
                       ",".join(expected.get("digests", ())).encode("ascii"),
                       expected.get("refusal", "").encode("ascii"), expected.get("rule"),
                       explanation.encode("ascii"))


def cli_cases(good):
    return {
        "validate-help": (["validate", "--help"], 0, VALIDATE_HELP, b""),
        "verify-help": (["verify", "--help"], 0, VERIFY_HELP, b""),
        "no-args": ([], 2, b"", USAGE),
        "unknown": (["unknown"], 2, b"", USAGE),
        "missing-both": (["validate"], 2, b"", VALIDATE_HELP),
        "missing-request": (["validate", good.vault], 2, b"", VALIDATE_HELP),
        "trailing-argument": ([*good.cli, good.request], 2, b"", VALIDATE_HELP),
        "unknown-option": (["validate", good.vault, "--bogus"], 2, b"", VALIDATE_HELP),
        "help-duplicate": (["validate", "--help", "--help"], 2, b"", VALIDATE_HELP),
        "raw-arg": (["validate", good.vault, b"\xff"], 2, b"", VALIDATE_HELP),
        "empty-path": (["validate", good.vault, ""], 2, b"", VALIDATE_HELP),
        "stdout-full": (good.cli, 1, b"", b"output-write\nCould not write or flush standard output.\n"),
    }


def compare_library(name, case):
    result = subprocess.run([LIB, "request", case.vault, case.request], check=True,
                            capture_output=True, env={})
    if result.stderr:
        raise ValueError(f"validator mismatch: {name}: unexpected library stderr")
    first, _, rest = result.stdout.partition(b"\n")
    observed = "accepted" if rest.startswith(b"vault ") else first.decode("ascii")
    expected = case.refusal.decode("ascii") if case.refusal else "accepted"
    if observed != expected:
        if observed != "accepted" and rest:
            observed += f" ({rest.decode('ascii').strip()})"
        raise ValueError(f"validator mismatch: {name}: expected {expected}, got {observed}")
    if case.refusal:
        expected_rule = case.rule.encode("ascii") + b"\n" if case.rule else b""
        if rest != expected_rule:
            raise ValueError(f"validator mismatch: {name}: expected rule {case.rule}, got {rest.decode('ascii').strip()}")
        return
    if rest != case.display:
        raise ValueError(f"validator mismatch: {name}: display differs")
    if first != case.digests:
        raise ValueError(f"validator mismatch: {name}: digests differ")


def compare_cli(name, case):
    result = subprocess.run([EXE, *case.cli], capture_output=True, env={})
    code = 1 if case.refusal else 0
    if result.returncode != code or result.stdout != case.display:
        raise ValueError(f"validate CLI mismatch: {name}: expected exit {code} and exact stdout, got {result.returncode}")
    if case.refusal:
        expected = case.refusal + b"\n" + case.explanation + b"\n"
        if result.stderr != expected:
            raise ValueError(f"validate CLI mismatch: {name}: expected stderr {expected!r}, got {result.stderr!r}")
    elif result.stderr:
        raise ValueError(f"validate CLI mismatch: {name}: unexpected stderr")


def compare_cli_invocations(good):
    for name, (args, code, out, err) in cli_cases(good).items():
        with (open("/dev/full", "wb") if name == "stdout-full" else nullcontext(subprocess.PIPE)) as target:
            result = subprocess.run([EXE, *args], stdout=target, stderr=subprocess.PIPE, env={})
        if (result.returncode, result.stdout or b"", result.stderr) != (code, out, err):
            raise ValueError(f"validate CLI mismatch: {name}: exit {result.returncode}, stderr {result.stderr!r}")


def compare_vectors():
    vector = json.loads((CASES / "bip143.json").read_text())
    result = subprocess.run([LIB, "sighash", vector["transaction"], vector["script"], str(vector["amount"])],
                            capture_output=True, check=True, env={})
    if result.stdout != (vector["digest"] + "\n").encode("ascii") or result.stderr:
        raise ValueError("validator mismatch: BIP143 P2SH-P2WSH SIGHASH_ALL")
    for row in json.loads((CASES / "payees.json").read_text()):
        result = subprocess.run([LIB, "payee", row["network"], row["script"]],
                                capture_output=True, check=True, env={})
        if result.stdout != (row["payee"] + "\n").encode("ascii") or result.stderr:
            raise ValueError(f"validator mismatch: payee {row['network']} {row['script']}")
    rows = json.loads((CASES / "descriptors.json").read_text())
    for row in (row for row in rows if "checksum" in row):
        result = subprocess.run([LIB, "checksum", row["descriptor"]], capture_output=True, check=True, env={})
        if result.stdout != (str(row["checksum"]).lower() + "\n").encode("ascii") or result.stderr:
            raise ValueError(f"validator mismatch: checksum of {row['descriptor']}, got {result.stdout!r}")
    rows = [row for row in rows if "checksum" not in row]
    rows += runpy.run_path(str(ROOT / "tests/destination_vectors.py"))["miniscripts"](Path(os.environ["BIP_VECTORS"]))
    request = "".join(f"{row['descriptor']}\t{row.get('branch', 0)}\t{row.get('index', 0)}\n" for row in rows)
    result = subprocess.run([LIB, "descriptors"], input=request, capture_output=True, check=True, text=True, env={})
    observed = result.stdout.splitlines()
    if result.stderr or len(observed) != len(rows):
        raise ValueError(f"validator mismatch: {len(observed)} answers for {len(rows)} descriptors {result.stderr}")
    for row, got in zip(rows, observed):
        expected = "unsupported" if row.get("unsupported") else row["script"] or "not-derivable"
        if got != expected:
            raise ValueError(f"validator mismatch: descriptor {row['source']} {row['descriptor']}, "
                             f"expected {expected}, got {got}")


def run(selected):
    cases = json.loads((CASES / "cases.json").read_text())
    with TemporaryDirectory(prefix="validator-cases-", dir=os.environ.get("TMPDIR") or ROOT / ".lake") as folder:
        scratch = Path(folder)
        vaults = ROOT / "tests/reader_sets"

        def compare(name):
            case = request_case(name, cases[name], CASES, vaults, scratch)
            compare_library(name, case)
            if not selected:
                compare_cli(name, case)

        with ThreadPoolExecutor(4) as pool:
            vectors = None if selected else pool.submit(compare_vectors)
            list(pool.map(compare, [selected] if selected else cases))
            if vectors:
                vectors.result()
        if not selected:
            compare_cli_invocations(request_case(SEED, cases[SEED], CASES, vaults, scratch))
    print(f"validator cases: {1 if selected else len(cases)} passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="?")
    try:
        run(parser.parse_args().case)
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
