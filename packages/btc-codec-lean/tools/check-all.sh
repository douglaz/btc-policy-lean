#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"

lake build
# Fresh replay includes the entire transitive import closure, including Init.
lake env leanchecker --fresh --verbose BtcCodec.AxiomAudit
lake env leanchecker --fresh --verbose VectorsMain
lake exe axiom-audit
lake exe codec-vectors
python3 - <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

with tempfile.TemporaryDirectory(dir=".lake") as temp:
    export = Path(temp, "vectors.json")
    subprocess.run(["lake", "exe", "codec-vectors", "--export-json", export], check=True)
    if export.read_bytes() != Path("vectors/golden-vectors.json").read_bytes():
        raise SystemExit("golden vector mismatch")
    for row in json.loads(export.read_bytes()):
        if row["type"] == "bip143":
            digest = hashlib.sha256(bytes.fromhex(row["preimage"])).digest()
            if hashlib.sha256(digest).hexdigest() != row["digest"]:
                raise SystemExit("external digest mismatch")
print("golden vectors and independent digest checks passed")
PY
python3 tools/check_controls.py
