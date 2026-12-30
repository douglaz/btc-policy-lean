"""Build and independently replay the S2.5 libraries inside the pinned shell."""

from pathlib import Path
import re
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = ("S25Core", "S25Proofs", "S25Exhibits")


STRAIGHT = ("S25_select", "S25_least", "S25_greatest", "S25_either")
FOLDS = ("S25_pairDuress_spec", "S25_NodeState_computeDeadline_spec__0")
DECISION = ("S25_pairDuress", "S25_NodeState_computeDeadline", "S25_NodeState_holderDecision")


def equal_work(root):
    """DUR-13: read the compiled holder decision. Its selections have no branch, its passes over the
    intents branch on nothing but the list, and nothing in it branches on the arm or a Duress bit."""
    source = (root / ".lake/build/ir/S25Core/Lifecycle.c").read_text(encoding="utf-8")
    parts = (re.match(r"\S+ (\w+)\([^;{]*\)\{\n", part) for part in source.split("\nLEAN_EXPORT "))
    bodies = {head[1]: head.string[head.end():] for head in parts if head and not head[1].endswith("___boxed")}

    def named(part):
        found = {name: body for name, body in bodies.items() if part in name}
        if not found:
            raise SystemExit(f"S25 holder decision: no compiled {part}")
        return found

    for part in STRAIGHT:
        for body in named(part).values():
            if re.search(r"\bif\b|\bgoto\b|\bswitch\b|\?|&&|\|\|", body):
                raise SystemExit(f"S25 holder decision: {part} branches")
    for part in FOLDS:
        for body in named(part).values():
            if "_localDuress_" not in body or re.search(r"\bif \((?!lean_obj_tag\()", body):
                raise SystemExit(f"S25 holder decision: {part} does not visit every record alike")
    for part in DECISION:
        for body in named(part).values():
            if branch := re.search(r"\bif \(v_(localDuress|duress|armed)_\d+_", body):
                raise SystemExit(f"S25 holder decision: {part} branches on {branch[1]}")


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
    equal_work(ROOT)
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
    if sys.argv[1:] == ["--equal-work"]:
        equal_work(ROOT)
    else:
        main()
