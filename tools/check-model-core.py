#!/usr/bin/env python3
"""Run before publishing. Compare `S25Core` with the formal model of the specification.

The specification proves its laws over `tools/formal/S25Core`, and this program runs its own copy. A
definition that differs must stand in `conformance/model-differences.txt` as `NAME DIGEST REASON`. The
digest covers both texts, so a later change on either side needs its reason read again. `Figures` is one
entry, since a change of any number there concerns each definition that states it. Comments, `@[req]` tags
and blank lines are not compared. An entry is the text from one declaration to the next. The check cannot
tell whether a reason is true.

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
# A string, a character, a line comment, or either end of a block comment.
TOKEN = re.compile(r'(?<!\w)r(#*)".*?"\1|"(?:\\.|[^"\\])*"|(?<![\w\'])\'(?:\\.[^\']*|[^\\\'])\'|--[^\n]*|/-|-/', re.S)
START = re.compile(r"(?:@\[[^]]*\] )?(?:(?:private|protected|noncomputable|unsafe|partial) )*"
                   r"(def|abbrev|theorem|structure|inductive|instance|class|opaque|axiom|mutual)\b ?([^\s:({\[]*)")


def uncommented(text):
    kept, depth, end = [], 0, 0
    while token := (TOKEN if depth == 0 else re.compile("/-|-/")).search(text, end):
        if depth == 0:
            kept.append(text[end:token.start()])
            kept.append(token[0] if token[0][0] in "r\"'" else " ")
        depth += (token[0] == "/-") - (token[0] == "-/")
        end = token.end()
    if depth:
        raise SystemExit("a block comment has no end")
    return "".join(kept) + text[end:]


def definitions(root):
    found = {}
    for path in [root / "S25Core.lean", *sorted((root / "S25Core").rglob("*.lean"))]:
        text = re.sub(r'@\[req "[^"]*"\]\s*', "", uncommented(path.read_text(encoding="utf-8")))
        module = ".".join(path.relative_to(root).with_suffix("").parts).removeprefix("S25Core.")
        name = module
        for line in text.splitlines():
            if module != "Figures" and (start := START.match(line)):
                name = f"{module}:{start[2] or start[1]}"
                while name in found:
                    name += "'"
            if line.strip():
                found[name] = found.get(name, "") + line.rstrip() + "\n"
    return found


def differences(model):
    ours, theirs = definitions(ROOT), definitions(model / "tools/formal")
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
            name, digest, reason = (line + "  ").split(" ", 2)
            if name in recorded or not reason.strip():
                raise SystemExit(f"{name} is recorded twice or without a reason")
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
