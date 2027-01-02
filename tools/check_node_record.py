"""Check the revision-5 node conformance record against the sources it cites."""

import ast
from collections import Counter
from pathlib import Path
import re
import sys

import yaml

RECORD = "conformance/minimal-node.yml"
REFERENCE = "docs/node.md"
SPECIFICATION_COMMIT = "70ce6fa5a927a4f05b328646af5bedc0f8cd76e1"
REQUIRED = ({f"L{i}" for i in range(1, 7)} | {"routes", "bounds"} |
            {f"{area}-{number}" for area, numbers in {
                "CHN": (2, 4, 9, 11, 12, 23, 24, 29, 30, 31),
                "SPN": (7, 8, 16, 18, 23, 25, 33, 39, 45, 47, 48),
                "DUR": (5, 9, 13, 22, 24, 29, 31, 37, 38),
                "NCH": (7, 8, 21, 22, 29, 32, 41, 43),
                "API": (1, 2, 4, 5, 6, 17, 18, 19, 20, 21, 26),
                "WIR": (4, 7, 9, 13, 14, 15, 16, 20, 21, 33, 34, 37, *range(38, 48)),
                "MAN": (2, 3, 7, 8, 9, 11, *range(14, 39), *range(40, 52)),
                "WTC": (2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 24),
                "OPR": (4, 12, 16, 17, 30, *range(32, 40), *range(42, 55), *range(56, 61), 62, 63, 65, 66, *range(72, 77), 78, 79, *range(82, 95)),
                "OPS": (2, 21, 30, 35, 59),
                "SEC": (36, 37, 42, 44),
                "STO": (1, 2, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16),
                "CNF": (18, 30, 41, 42, 48, 56, 72, 77, 78, 82, 83, 84, 85, 89, 91, 92, 94, 102, 109, 114, 116, *range(119, 125), 126, 137, 151, 158, 159, 162, 163, 166, *range(169, 178), 179, 180, 181, *range(183, 197)),
            }.items() for number in numbers})
UNSUPPORTED = {"F22", "live-recovery", "live-faults", "separate-backends", "public-networks"}
# The files each run executes. journey is tests/node/journey.sh, chain-sync is
# tests/node/chain_sync.sh and multihost is tests/regtest/multihost.sh; the rest are gate stages.
RUNS = {
    "journey": {"tests/node/journey.py"},
    "chain-sync": {"tests/node/chain_sync.py"},
    "node-lifecycle": {"tests/node/lifecycle.py", "Tests/NodeTest/Lifecycle.lean"},
    "node-connection-limits": {"tests/node/lifecycle.py"},
    "node-backend": {"Tests/NodeTest/Backend.lean", "Tests/NodeTest/Chain.lean"},
    "s25": {"tools/s25_gate.py"},
    "s25-state": {"Tests/NodeTest/S25State.lean"},
    "s25-ingress": {"tests/s25_ingress.py", "Tests/NodeTest/S25Ingress.lean", "Tests/NodeTest/S25Assembly.lean"},
    "revision-five": {"tests/revision_five.py", "Tests/NodeTest/RevisionFive.lean"},
    "node-config": {"tests/node/ceremony.py", "Tests/NodeTest/Config.lean"},
    "node-kdf-vectors": {"tests/node/kdf_vectors.py", "Tests/NodeTest/Kdf.lean"},
    "node-key-heap": {"tests/node/scan_key_heap.py", "Tests/NodeTest/Kdf.lean"},
    "node-kit": {"tests/node/kit.py", "tests/node/ceremony_desk.py", "tests/node/ceremony_files.py", "tests/node/watch.py",
                 "tests/node/watch_queue.py",
                 "tests/node/submit.py", "tests/node/escape_wallet.py"},
    "node-plan": {"tests/node/plan.py"},
    "node-hardware": {"tests/node/hardware.py"},
    "node-setup": {"tests/node/setup_checks.py", "Tests/NodeTest/Setup.lean"},
    "run": {"tests/regtest/federation.py"},
    "node-walk": {"tools/Walk.lean"},
    "node-tls": {"tests/node/tls.py", "tests/node/tls_checks.py", "tests/node/lifecycle.py", "Tests/NodeTest/Tls.lean"},
    "multihost": {"tests/regtest/multihost.py"},
}
DRIVERS = {
    "node-backend": "tests/node/backend.py",
    "node-lifecycle": "tests/node/lifecycle.py", "node-connection-limits": "tests/node/lifecycle.py",
    "s25": "tools/s25_gate.py", "s25-state": "s25-state", "s25-ingress": "tests/s25_ingress.py", "revision-five": "tests/revision_five.py",
    "node-config": "node_config", "node-kdf-vectors": "node_kdf_vectors", "node-kit": "tests/node/kit.py",
    "node-plan": "tests/node/plan.py",
    "node-hardware": "tests/node/hardware.py",
    "node-setup": "tests/node/setup_checks.py",
    "node-key-heap": "key_heap_command", "node-walk": "node_walk", "node-tls": "tests/node/tls_checks.py",
}
# The prefix each program puts before the failure message it prints.
PROGRAM = re.compile(r"^(?:node-test|lifecycle|kit|submit|plan|hardware): ")
FAILURE = re.compile(r'\b(?:check|throw|logError)\b')
LEAN_TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|--|/-|-/')


class UniqueLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        keys = [key.value for key, _ in node.value]
        require(len(keys) == len(set(keys)), f"duplicate key at line {node.start_mark.line + 1}")
        return super().construct_mapping(node, deep)


def require(condition, diagnostic):
    if not condition:
        raise ValueError(diagnostic)


def text(value):
    return isinstance(value, str) and bool(value.strip())


def names(value):
    return isinstance(value, list) and all(map(text, value)) and len(set(value)) == len(value)


def fields(value, expected, where):
    require(isinstance(value, dict) and set(value) == expected, f"{where}: fields differ")


def call_name(node):
    return getattr(node, "attr", getattr(node, "id", None))


def messages(node, bindings):
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        yield node.value
    elif isinstance(node, ast.JoinedStr) and node.values and isinstance(node.values[0], ast.Constant):
        yield node.values[0].value
    elif isinstance(node, ast.IfExp):
        yield from messages(node.body, bindings)
        yield from messages(node.orelse, bindings)
    elif isinstance(node, ast.Name) and node.id in bindings:
        yield from messages(bindings[node.id], {})
    elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        for left in messages(node.left, bindings):
            for right in messages(node.right, bindings):
                yield left + right


def call_messages(tree, positions, bindings):
    for call in ast.walk(tree):
        if isinstance(call, ast.Call):
            position = positions.get(call_name(call.func))
            if position is not None and len(call.args) > position:
                yield from messages(call.args[position], bindings)


def python_failures(source):
    tree = ast.parse(source)
    yield from call_messages(tree, {"insist": 1, "until": 2, "refused": 2, "says": 3, "case": 0}, {})
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            yield from messages(node.msg, {})
        if isinstance(node, ast.Raise) and isinstance(node.exc, ast.Call):
            yield from call_messages(node.exc, {"SystemExit": 0, "ValueError": 0}, {})


def lean_comments(source):
    position, depth = 0, 0
    while match := LEAN_TOKEN.search(source, position):
        token = match.group()
        if token == "/-" and not depth:
            start = match.start()
        if token == "/-":
            depth += 1
        if token == "-/" and depth:
            depth -= 1
            if not depth:
                yield start, match.end()
        position = match.end()
        if token == "--" and not depth:
            end = source.find("\n", position)
            position = len(source) if end < 0 else end
            yield match.start(), position
        elif token.startswith('"') and depth:
            position = match.start() + 1


def lean_without_comments(source):
    for start, end in reversed(list(lean_comments(source))):
        source = source[:start] + re.sub(r"[^\n]", " ", source[start:end]) + source[end:]
    return source


def lean_failures(source):
    source = lean_without_comments(source)
    context = []
    for line in source.splitlines():
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        while context and context[-1][0] >= indent:
            context.pop()
        if FAILURE.search(LEAN_TOKEN.sub("", line)) or any(fails for _, fails in context):
            for match in re.finditer(r'(?:[sm]!)?"(?:\\.|[^"\\])*"', line):
                literal = match.group()
                if literal.startswith('"'):
                    yield literal[1:-1]
                elif "{" in literal:
                    yield literal[3:literal.index("{")]
        context.append((indent, bool(FAILURE.search(LEAN_TOKEN.sub("", line)))))


def plant_strings(tree):
    """Read only the diagnostic arguments of the control's failure checks."""
    strings = {}
    positions = {"expect_failure": 2, "s25_partial_failure": 2, "expect_walk_rejection": 1}
    for node in ast.walk(tree):
        if not isinstance(node, ast.FunctionDef):
            continue
        for decorator in node.decorator_list:
            if isinstance(decorator, ast.Call) and call_name(decorator.func) == "plant":
                name = decorator.args[0]
                if isinstance(name, ast.Constant):
                    strings[name.value] = set(call_messages(node, positions, {}))
        for loop in node.body:
            if not isinstance(loop, ast.For) or not isinstance(loop.target, ast.Tuple) or not isinstance(loop.iter, ast.Tuple):
                continue
            for action in loop.body:
                if not isinstance(action, ast.FunctionDef):
                    continue
                for decorator in action.decorator_list:
                    if not isinstance(decorator, ast.Call) or call_name(decorator.func) != "plant":
                        continue
                    for row in loop.iter.elts:
                        bindings = dict(zip((part.id for part in loop.target.elts), row.elts, strict=True))
                        name = bindings[decorator.args[0].id].value
                        strings[name] = set(call_messages(action, positions, bindings))
    return strings


def registered_runs(root, tree):
    runs = {"journey", "chain-sync", "multihost", "run"}
    for run, script, flags, shell in (("journey", "tests/node/journey", "--net ", "tests/node/journey.sh"),
                                      ("chain-sync", "tests/node/chain_sync", "--net ", "tests/node/chain_sync.sh"),
                                      ("multihost", "tests/regtest/multihost", "--net ", "tests/regtest/multihost.sh"),
                                      ("run", "tests/regtest/federation", "--net ", "tests/regtest/run.sh")):
        launcher = (root / shell).read_text()
        require(re.search(rf'^\s*(?:exec )?sh tests/node/live-ram\.sh {flags}python3 -I {re.escape(script)}\.py(?:\s|$)',
                          launcher, re.M), f"{run} does not execute {script}.py")
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(call_name(target) in ("CHECKS", "NODE_CHECKS") for target in node.targets):
            for name, driver in (entry.elts for entry in node.value.elts):
                expected = DRIVERS.get(name.value)
                if expected and any(expected in (getattr(part, "value", None), call_name(part))
                                    for part in ast.walk(driver)):
                    runs.add(name.value)
    return runs


def declared_theorems(root):
    """Theorem names with their namespaces, read from the S25 proofs, the node
    agreement and the escape wallet check, which the full gate compiles and replays."""
    found = set()
    for path in sorted((root / "S25Proofs").glob("*.lean")) + [
            root / "S25Exhibits/Assertions.lean", root / "Node/S25Agreement.lean",
            root / "Verifier/EscapeWallet.lean"]:
        source = lean_without_comments(path.read_text())
        spaces = []
        for line in source.splitlines():
            if match := re.match(r"namespace ([\w.]+)\s*$", line):
                spaces.append(match[1])
            elif re.match(r"end [\w.]+\s*$", line) and spaces:
                spaces.pop()
            elif match := re.match(r"(?:private )?theorem ([\w.]+)", line):
                found.add(".".join(spaces + [match[1]]))
    return found


def check_reference(root):
    reference = (root / REFERENCE).read_text()
    for needle in ("../conformance/minimal-node.yml", "tests/node/journey.sh", "## What the tests do not cover"):
        require(needle in reference, f"{REFERENCE} omits {needle}")
    require("docs/node.md" in (root / "README.md").read_text(), f"README.md does not link {REFERENCE}")


def check(root):
    gate = ast.parse((root / "tools/gate.py").read_text())
    record = yaml.load((root / RECORD).read_text(), Loader=UniqueLoader)
    fields(record, {"schema_version", "specification", "specification_commit", "profile", "evidence", "requirements",
                    "unsupported"}, "node record")
    require(record["schema_version"] == 2 and record["profile"] == "loopback-and-routable-regtest"
            and "revision 5" in record["specification"], "node profile or specification differs")
    require(record["specification_commit"] == SPECIFICATION_COMMIT, "specification commit differs from the pin")
    plants, runs = plant_strings(gate), registered_runs(root, gate)
    corpus, rows, excluded = record["evidence"], record["requirements"], record["unsupported"]
    assertions = {}
    for name, entry in corpus.items():
        fields(entry, {"run", "source", "assertion", "plants"}, name)
        run, source, assertion = entry["run"], entry["source"], entry["assertion"]
        require(run in runs, f"{name}: unknown run {run}")
        require((root / source).is_file(), f"{name}: missing source {source}")
        require(source in RUNS[run], f"{name}: {run} does not run {source}")
        if source not in assertions:
            failures = python_failures if source.endswith(".py") else lean_failures
            assertions[source] = set(failures((root / source).read_text()))
        require(assertion in assertions[source], f"{name}: unknown runtime assertion")
        require(names(entry["plants"]), f"{name}: invalid planted controls")
        for plant in entry["plants"]:
            require(plant in plants, f"{name}: unknown planted control {plant}")
            expected = {PROGRAM.sub("", value) for value in plants[plant]}
            require(assertion in expected or
                    (assertion.endswith(" ") and any(value.startswith(assertion) for value in expected)),
                    f"{name}: planted control {plant} does not expect this assertion")
    require(set(rows) == REQUIRED, f"requirement inventory differs: {sorted(set(rows) ^ REQUIRED)}")
    require(set(excluded) == UNSUPPORTED and all(map(text, excluded.values())), "unsupported inventory differs")
    used, theorems = set(), set()
    for ident, row in rows.items():
        status = row.get("status") if isinstance(row, dict) else None
        fields(row, {"status", "evidence", "theorems"} | ({"limit"} if status != "pass" else set()), ident)
        require(status in {"pass", "partial"} and names(row["evidence"]) and row["evidence"]
                and names(row["theorems"]), f"{ident}: invalid status, evidence or theorems")
        require(status == "pass" or text(row["limit"]), f"{ident}: missing evidence limit")
        for name in row["evidence"]:
            require(name in corpus, f"{ident}: unknown evidence reference: {name}")
        used.update(row["evidence"])
        theorems.update(row["theorems"])
    require(used == set(corpus), f"orphan runtime evidence: {sorted(set(corpus) - used)}")
    unknown = sorted(theorems - declared_theorems(root))
    require(not unknown, f"unknown theorem: {', '.join(unknown)}")
    check_reference(root)
    counts = Counter(row["status"] for row in rows.values())
    print(f"node record: {len(rows)} requirements ({counts['pass']} pass, {counts['partial']} partial), "
          f"{len(corpus)} runtime assertions, {len(theorems)} theorems, "
          f"{len({p for e in corpus.values() for p in e['plants']})} planted controls")


if __name__ == "__main__":
    try:
        check(Path(__file__).resolve().parents[1])
    except (OSError, ValueError, TypeError, KeyError, AttributeError, SyntaxError, yaml.YAMLError) as error:
        sys.exit(f"node record: {error}")
