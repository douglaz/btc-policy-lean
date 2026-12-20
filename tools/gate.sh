#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == quick ]]; then
    # Quick counts from here and stops itself first; this limit is only its backstop.
    export QUICK_STARTED=$EPOCHSECONDS
    exec timeout --kill-after=2s 117s nix develop --no-update-lock-file \
        --command python3 -I tools/gate.py "$@"
fi
exec python3 tools/gate.py "$@"
