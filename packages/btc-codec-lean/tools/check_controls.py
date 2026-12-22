"""Compile each mutant in an isolated overlay and require the expected diagnostic."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

LIB = Path(".lake/build/lib/lean").resolve()
AUDIT = Path(".lake/build/bin/axiom-audit").resolve()


def control(name, module, before, after, diagnostic):
    source = Path("VectorsMain.lean") if module == "VectorsMain" else Path("BtcCodec", module + ".lean")
    original = source.read_text()
    if original.count(before) != 1:
        raise ValueError(f"{name} needs a unique mutation site")
    with tempfile.TemporaryDirectory(dir=".lake") as temp:
        root = Path(temp).resolve()
        # Copy compiled imports so the interpreter sees only this mutation.
        for file in LIB.rglob("*.olean"):
            dest = root / file.relative_to(LIB)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(file, dest)
        (root / source).write_text(original.replace(before, after))
        env = dict(os.environ, LEAN_PATH=str(root))
        build = subprocess.run(["lean", "-o", source.with_suffix(".olean"), source],
                               cwd=root, env=env, capture_output=True, text=True)
        if build.returncode:
            raise RuntimeError(build.stdout + build.stderr)
        cmd = ([AUDIT] if module in {"AxiomAudit", "VectorsMain"} else
               ["lean", "--run", Path("VectorsMain.lean").resolve()])
        result = subprocess.run(cmd, cwd=root, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode != 1 or diagnostic not in result.stdout:
            raise RuntimeError(f"{name} expected {diagnostic!r}, got {result.returncode}\n"
                               + result.stdout)
        print(f"caught {name}")


def check_minimality_proof():
    source = Path("BtcCodec/CompactSize.lean").read_text()
    mutant = source.replace("if low ≤ n then", "if low ≤ n + 1 then", 1)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=mutant,
                            capture_output=True, text=True)
    if (result.returncode != 1 or "Tactic `rfl` failed" not in result.stdout
            or "if low ≤ n + 1 then" not in result.stdout):
        raise RuntimeError("minimality proof control failed\n" + result.stdout + result.stderr)
    print("caught nonminimal CompactSize in the proof")


def main():
    check_minimality_proof()
    control("missing size", "CompactSize", "| [] => none", "| [] => some (0, [])",
            "vector failed: invalid compact size")
    control("unknown witness flag", "Tx", "if flag ≠ 1", "if flag = 0",
            "vector failed: invalid transaction")
    control("trailing byte", "Tx", "if rest.isEmpty then", "if rest.length ≤ 1 then",
            "vector failed: invalid transaction")
    control("missing single output", "Bip143", "| none => zeroHash",
            "| none => hash []", "vector failed: p2wsh sighash 3")
    control("ignored anyone-can-pay", "Bip143", "flags &&& anyoneCanPay != 0",
            "flags &&& 0 != 0", "vector failed: p2sh-p2wsh sighash 129")
    control("fee rounded down", "Dust", "relay * size + 999", "relay * size + 0",
            "vector failed: dust rounding")
    for name, module, code, dependency in [
        ("unproved theorem", "VectorsMain", "theorem unproved : True := by sorry",
         "sorryAx in unproved"),
        ("custom assumption", "AxiomAudit", "axiom planted : True\ntheorem usesIt : True := planted",
         "planted in usesIt"),
        ("compiler reduction", "AxiomAudit", "theorem reduced : 1 + 1 = 2 := by native_decide",
         "reduced._native.native_decide."),
    ]:
        anchor = "import BtcCodec.Vectors"
        control(name, module, anchor, anchor + "\n" + code,
                "forbidden dependency " + dependency)


if __name__ == "__main__":
    main()
