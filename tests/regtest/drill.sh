#!/usr/bin/env bash
# The operator drill: a regtest federation of five network-separated guardians, set up, run,
# frozen, recovered, backed up and retired through the installed binaries only.
# Run from any checkout; it enters the pinned development shell when needed. The drill record
# goes to DRILL_RECORD, or to .lake/drill-record.json.
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
    exec nix develop --no-update-lock-file --command bash tests/regtest/drill.sh "$@"
fi
lake build btc-policy-node btc-policy-operator btc-policy-verify
record=${DRILL_RECORD:-$PWD/.lake/drill-record.json}
# Private PID, mount and network namespaces: the bridge, the hosts, the tmpfs and every process
# die with the run.
exec sh tests/node/live-ram.sh --net python3 -I tests/regtest/drill.py .lake/build/bin "$record"
