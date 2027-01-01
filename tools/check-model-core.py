#!/usr/bin/env python3
"""Run before publishing. Compare `S25Core` with the formal model of the specification.

The specification proves its laws over `tools/formal/S25Core`, and this program runs its own copy. A
definition that differs must stand in `conformance/model-differences.txt` as `NAME DIGEST REASON`. The
digest covers both texts, so a later change on either side needs its reason read again. `Figures` is one
entry, since a change of any number there concerns each definition that states it. Comments, `@[req]` tags
and layout are not compared.

`check-model-core.py [SPECIFICATION]` reads a local checkout. Without it, it fetches the commit that
`conformance/minimal-node.yml` names, so it needs the network and is not part of the gate.
"""

import hashlib
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "conformance/model-differences.txt"
SPEC = "https://github.com/douglaz/btc-policy-spec"
START = re.compile(r"(?:@\[[^]]*\] )?(?:(?:private|protected|noncomputable|unsafe|partial) )*"
                   r"(def|abbrev|theorem|structure|inductive|instance|class|opaque|axiom|mutual)\b ?([^\s:({\[]*)")


def definitions(core):
    found = {}
    for path in sorted(core.glob("*.lean")):
        text, depth = "", 0
        for part in re.split(r"(/-|-/)", path.read_text(encoding="utf-8")):
            depth += (part == "/-") - (part == "-/")
            text += part if depth == 0 and part != "-/" else ""
        text = re.sub(r"--.*", "", re.sub(r'@\[req "[^"]*"\]\s*', "", text))
        name = path.stem
        for line in text.splitlines():
            if path.stem != "Figures" and (start := START.match(line)):
                name = f"{path.stem}:{start[2] or start[1]}"
                while name in found:
                    name += "'"
            found[name] = " ".join((found.get(name, "") + " " + line).split())
    return found


def differences(model):
    ours, theirs = definitions(ROOT / "S25Core"), definitions(model / "tools/formal/S25Core")
    if not ours or not theirs:
        raise SystemExit("no S25Core found")
    return {name: hashlib.sha256(f"{ours.get(name)}\n{theirs.get(name)}".encode()).hexdigest()[:12]
            for name in sorted(ours | theirs) if ours.get(name) != theirs.get(name)}


def fetch(directory):
    pin = re.search(r"^spec(?:ification)?_commit: ([0-9a-f]{40})$",
                    (ROOT / "conformance/minimal-node.yml").read_text(encoding="utf-8"), re.M)[1]
    for command in (("init", "--quiet"), ("fetch", "--quiet", "--depth=1", SPEC, pin),
                    ("checkout", "--quiet", "FETCH_HEAD")):
        subprocess.run(("git", "-C", directory, *command), check=True)
    return Path(directory)


def main():
    recorded = {}
    for line in RECORD.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            name, digest, reason = line.split(" ", 2)
            recorded[name] = digest
    with TemporaryDirectory() as directory:
        found = differences(Path(sys.argv[1]) if len(sys.argv) > 1 else fetch(directory))
    for name, digest in found.items():
        if recorded.get(name) != digest:
            print(f"differs from the model without a recorded reason: {name} {digest}", file=sys.stderr)
    for name in recorded.keys() - found.keys():
        print(f"recorded, but equal to the model: {name}", file=sys.stderr)
    if found != recorded:
        return 1
    print(f"PASS: S25Core is the model's, but for {len(found)} definitions with a recorded reason")
    return 0


if __name__ == "__main__":
    sys.exit(main())
