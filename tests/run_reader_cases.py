"""Compare the public reader with the independent artifact case list."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SETS = ROOT / "tests/reader_sets"
EXE = ROOT / ".lake/build/bin/btc-policy-verify"
SYNOPSIS = b"Usage: btc-policy-verify verify <artifact-dir>\n"
GLOBAL_SYNOPSIS = SYNOPSIS + b"Usage: btc-policy-verify validate <artifact-dir> <request-file>\n"
REFUSAL_EXPLANATION = b"The public ceremony artifacts could not be verified.\n"


def report_bytes(report):
    return (json.dumps(report, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")


def refusal_code(outcome):
    code = outcome["refusal"]
    return f"{code}:{outcome['node_index']}" if "node_index" in outcome else code


def expected_artifact(outcome):
    if "report" in outcome:
        return 0, report_bytes(outcome["report"]), b""
    return 1, b"", refusal_code(outcome).encode("ascii") + b"\n" + REFUSAL_EXPLANATION


def cli_cases(directory):
    return {
        "help": (["verify", "--help"], (0, SYNOPSIS, b"")),
        "no-arguments": ([], (2, b"", GLOBAL_SYNOPSIS)),
        "unknown-command": (["unknown"], (2, b"", GLOBAL_SYNOPSIS)),
        "bare-help": (["--help"], (2, b"", SYNOPSIS)),
        "unknown-option": (["verify", "-unknown"], (2, b"", SYNOPSIS)),
        "missing-directory": (["verify"], (2, b"", SYNOPSIS)),
        "empty-directory": (["verify", ""], (2, b"", SYNOPSIS)),
        "duplicate-help": (["verify", "--help", "--help"], (2, b"", SYNOPSIS)),
        "trailing-directory": (["verify", directory, directory], (2, b"", SYNOPSIS)),
        "non-utf8-argument": (["verify", b"\xff"], (2, b"", SYNOPSIS)),
        "stdout-full": (["verify", directory], (1, b"",
                        b"output-write\nCould not write or flush standard output.\n")),
    }


def run_reader(cases, selected):
    names = [selected] if selected else list(cases)
    for name in names:
        if name not in cases:
            raise ValueError(f"unknown reader case {name}")
    output = subprocess.run(
        [ROOT / ".lake/build/bin/readerCases", SETS, *names],
        check=True, capture_output=True, text=True,
    ).stdout.splitlines()
    if len(output) != len(names):
        raise ValueError(f"reader printed {len(output)} lines for {len(names)} cases")
    for name, line in zip(names, output):
        printed, separator, observed = line.partition("\t")
        if separator != "\t" or printed != name:
            raise ValueError(f"unexpected reader output for {name}: {line!r}")
        outcome = cases[name]
        expected = (report_bytes(outcome["report"]).decode("ascii").rstrip("\n")
                    if "report" in outcome else refusal_code(outcome))
        if observed != expected:
            label = "accepted" if observed.startswith("{") else observed
            expected_label = "canonical report" if "report" in outcome else expected
            raise ValueError(f"reader mismatch: {name}: expected {expected_label}, got {label}")
    print(f"reader cases: {len(names)} passed")


def check_cli(name, expected, code, out, err):
    if code != expected[0]:
        raise ValueError(f"CLI mismatch: {name}: expected exit {expected[0]}, got {code}")
    if out != expected[1]:
        raise ValueError(f"CLI mismatch: {name}: stdout differs")
    if err != expected[2]:
        raise ValueError(f"CLI mismatch: {name}: stderr differs: {err!r}")


def run_cli(cases, selected):
    invocations = {name: (["verify", SETS / name], expected_artifact(outcome))
                   for name, outcome in cases.items()}
    invocations.update(cli_cases(SETS / "good-bitcoin"))
    names = [selected] if selected else list(invocations)
    for name in names:
        args, expected = invocations[name]
        if name == "stdout-full":
            with open("/dev/full", "wb") as full:
                result = subprocess.run([EXE, *args], stdout=full, stderr=subprocess.PIPE, env={})
        else:
            result = subprocess.run([EXE, *args], capture_output=True, env={})
        check_cli(name, expected, result.returncode, result.stdout or b"", result.stderr)
    print(f"command-line cases: {len(names)} passed")
    if not selected:
        manifest_whitespace()


def manifest_whitespace():
    with tempfile.TemporaryDirectory() as path:
        directory = Path(path) / "artifact"
        shutil.copytree(SETS / "good-bitcoin", directory)
        manifest = directory / "manifest.json"
        contents = manifest.read_bytes()
        for name, data, refusal in (("leading vertical tab", b"\x0b" + contents, b"json:syntax"),
                                    ("trailing form feed", contents + b"\x0c", b"json:trailing-data")):
            manifest.write_bytes(data)
            result = subprocess.run([EXE, "verify", directory], capture_output=True, env={})
            expected = (1, b"", refusal + b"\n" + REFUSAL_EXPLANATION)
            check_cli(name, expected, result.returncode, result.stdout, result.stderr)
    print("manifest whitespace: 2 cases passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="?")
    parser.add_argument("--cli", action="store_true")
    try:
        options = parser.parse_args()
        cases = json.loads((SETS / "cases.json").read_text())
        (run_cli if options.cli else run_reader)(cases, options.case)
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
