"""Check the validator's evidence references and exact refusal documentation."""

import json
from pathlib import Path
import re
import runpy
from tempfile import TemporaryDirectory

import yaml


RECORD = Path("conformance/transaction-group-validator.yml")
DOCUMENT = Path("docs/validator.md")
CASES = Path("tests/validator_cases")
# OPR-26, OPR-27 and OPR-28 are withdrawn at the pinned specification commit.
REQUIRED_CLAUSES = {f"OPR-{number}" for number in (20, 21, 22, 23, 24, 25, 29)} | {"CNF-118", "CNF-119"}
WITHDRAWN_CLAUSES = {"MAN-13", "OPR-26", "OPR-27", "OPR-28"}
INDEPENDENCE = {"independent", "same family", "separate binary", "document comparison", "none"}
LIST_FIELDS = (
    "source_paths", "proof_refs", "test_refs", "published_vectors", "negative_controls",
    "evidence_refs", "library_families", "premises", "excluded_cases", "findings",
)


def read_json(path):
    return json.loads(path.read_bytes())


def inventory(root):
    validator = read_json(root / CASES / "cases.json")
    vectors = {name: read_json(root / CASES / name)
               for name in ("bip143.json", "payees.json", "descriptors.json")}
    runner = runpy.run_path(str(root / "tests/run_validator_cases.py"))
    sample = runner["RequestCase"](Path("vault"), Path("request"), b"", b"", b"", None, b"")
    return validator, {
        "validator": set(validator),
        "reader": set(read_json(root / "tests/reader_sets/cases.json")),
        "cli": set(runner["cli_cases"](sample)),
        "derivation": {line.split("\t", 1)[0]
                       for line in (root / "tests/derivation_vectors.tsv").read_text().splitlines()},
        "vector": set(vectors),
        "published": {"BIP143", "BIP379", *(row["source"] for rows in (vectors["payees.json"], vectors["descriptors.json"])
                                for row in rows if row.get("source", "").startswith("BIP"))},
        "check": {"display-output-word"},
    }


def check_display_words(cases, require):
    for name, case in cases.items():
        for line in case.get("display", "").splitlines():
            if line.startswith("  output "):
                require("transaction" not in line, f"display output contains transaction: {name}")


def check_refusals(root, cases, require):
    generator = runpy.run_path(str(root / "tests/generate_validator_cases.py"))
    expected = generator["GENERAL_EXPLANATIONS"] | generator["SINGLE_CODE_EXPLANATIONS"]
    common = generator["INCONSISTENT"]
    expected["stage-2:*:PSBT_INCONSISTENT"] = common
    expected.update({f"stage-2:{member}:*": explanation
                     for member, explanation in generator["STAGE_TWO"].items()})
    marker = "### Exact second lines\n"
    document = (root / DOCUMENT).read_text()
    require(document.count(marker) == 1, "missing or duplicate exact refusal table")
    rows = re.findall(r"^\| `([^`]+)` \| [^|]+ \| ([^|]+) \|$", document.split(marker)[1], re.M)
    documented = dict(rows)
    require(len(rows) == len(documented), "duplicate documented refusal family")
    for family, explanation in expected.items():
        require(family in documented, f"undocumented refusal family: {family}")
        require(documented[family] == explanation, f"refusal explanation differs: {family}")
    require(expected.keys() == documented.keys(), "unknown documented refusal family")
    for name, case in cases.items():
        if code := case.get("refusal"):
            explanation = generator["refusal_explanation"](code)
            require(case.get("explanation") == explanation, f"recorded refusal explanation differs: {name}")


def check_proofs(root, proofs, command, require):
    if not proofs:
        return
    source = ["import Verifier", "import Lean", "", "run_cmd do", "  let env ← Lean.getEnv"]
    for name in sorted(proofs):
        require(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+", name), f"invalid theorem name: {name}")
        source += [f"  match env.find? `{name} with", "  | some (.thmInfo _) => pure ()",
                   f'  | _ => throwError "unknown theorem: {name}"']
    with TemporaryDirectory(dir=root / ".lake") as directory:
        probe = Path(directory) / "ValidatorRecord.lean"
        probe.write_text("\n".join(source) + "\n")
        command(("lake", "env", "lean", probe.relative_to(root)), root)


def check(root, controls, validator_controls, stages, command, require):
    data = yaml.safe_load((root / RECORD).read_text())
    statuses = data["status_vocabulary"]
    cases, evidence = inventory(root)
    evidence["stage"] = stages
    seen_rows = set()
    seen_cases = set()
    seen_controls = set()
    covered_clauses = set()
    proofs = set()
    for row in data["requirements"]:
        ident = row["id"]
        require(ident not in seen_rows, f"duplicate validator row: {ident}")
        seen_rows.add(ident)
        require(row["status"] in statuses, f"{ident}: unknown status")
        require(row["independence"] in INDEPENDENCE, f"{ident}: unknown independence label")
        for field in LIST_FIELDS:
            require(isinstance(row[field], list) and all(isinstance(value, str) for value in row[field]),
                    f"{ident}: expected list of strings in {field}")
        # Clause names follow the pinned baseline, which this repository no longer vendors.
        filename, _, clause = row["owning_clause"].partition("#")
        require(re.fullmatch(r"[0-9]{2}-[a-z0-9-]+\.md", filename), f"{ident}: invalid clause file")
        require(re.fullmatch(r"[A-Z]+-[0-9]+", clause), f"{ident}: invalid clause name: {row['owning_clause']}")
        require(ident.split("/", 1)[0] == clause, f"{ident}: row and owning clause disagree")
        require(clause not in WITHDRAWN_CLAUSES, f"{ident}: withdrawn clause")
        covered_clauses.add(clause)
        for path in row["source_paths"]:
            require((root / path).is_file(), f"{ident}: absent source path: {path}")
        for ref in row["test_refs"] + row["published_vectors"]:
            kind, _, name = ref.partition(":")
            require(name in evidence.get(kind, ()), f"{ident}: unknown evidence reference: {ref}")
            if kind == "validator":
                seen_cases.add(name)
        for name in row["negative_controls"]:
            require(name in controls, f"{ident}: unknown planted control: {name}")
            seen_controls.add(name)
        proofs.update(row["proof_refs"])
    require(not (missing := REQUIRED_CLAUSES - covered_clauses),
            f"missing required clauses: {', '.join(sorted(missing))}")
    require(not (missing := cases.keys() - seen_cases),
            f"unreferenced validate cases: {', '.join(sorted(missing))}")
    require(not (missing := validator_controls - seen_controls),
            f"unreferenced validator controls: {', '.join(sorted(missing))}")
    check_refusals(root, cases, require)
    check_display_words(cases, require)
    check_proofs(root, proofs, command, require)
