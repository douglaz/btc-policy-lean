"""Build and independently replay the S2.5 libraries inside the pinned shell."""

from pathlib import Path
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = ("S25Core", "S25Proofs", "S25Exhibits")


def run(*args):
    print(f"+ {' '.join(args)}", flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def main():
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    declared = {target["name"] for target in lake.get("lean_lib", ())}
    if not declared.intersection(LIBRARIES):
        if any((ROOT / path).exists() for name in LIBRARIES for path in (name, f"{name}.lean")):
            raise ValueError("S25 sources require S25 Lake libraries")
        print("S25 libraries have yet to be declared", flush=True)
        return
    if not set(LIBRARIES) <= declared:
        raise ValueError("incomplete S25 library declarations")
    run("lake", "build", *LIBRARIES, "Node.S25Agreement", "BtcCodec", "fed-trace-replay")
    run(".lake/build/bin/fed-trace-replay")
    # The exhibit root imports both other libraries. A fresh replay checks the
    # entire import closure, so replay it once, alongside the independent
    # axiom audit and planted controls.
    replay = ("lake", "env", "leanchecker", "--fresh", "S25Exhibits")
    print(f"+ {' '.join(replay)}", flush=True)
    checker = subprocess.Popen(replay, cwd=ROOT)
    try:
        for root in ("Node.S25Agreement", "BtcCodec", "Tests.FedTraceReplay"):
            run("lake", "env", "leanchecker", "--fresh", root)
        run(sys.executable, "-I", "tools/s25_controls.py")
    finally:
        code = checker.wait()
    if code:
        raise subprocess.CalledProcessError(code, replay)


if __name__ == "__main__":
    main()
