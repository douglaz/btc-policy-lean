"""Check the native Lean derivation runner against the committed vectors."""

from pathlib import Path
import subprocess
import sys


def main():
    cases = [line.split("\t") for line in Path("tests/derivation_vectors.tsv").read_text().splitlines()]
    if len(sys.argv) == 2:
        cases = [case for case in cases if case[0] == sys.argv[1]]
    if not cases or len({case[0] for case in cases}) != len(cases):
        raise ValueError("missing or duplicate derivation cases")
    requests = "".join("\t".join(case[:-1]) + "\n" for case in cases)
    result = subprocess.run([".lake/build/bin/derivationVectors"], input=requests,
                            text=True, capture_output=True, check=True)
    if result.stderr:
        raise ValueError(result.stderr)
    expected = [f"{case[0]}\t{case[-1]}\n" for case in cases]
    for wanted, observed in zip(expected, result.stdout.splitlines(keepends=True), strict=True):
        if observed != wanted:
            label, value = wanted.rstrip("\n").split("\t", 1)
            print(f"derivation mismatch: {label}: expected {value}, got {observed.rstrip()}", file=sys.stderr)
            return 1
    print(f"{len(cases)} derivation vectors matched")
    return 0


if __name__ == "__main__":
    sys.exit(main())
