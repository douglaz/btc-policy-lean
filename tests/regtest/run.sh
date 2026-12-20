#!/usr/bin/env bash
# Five-backend 3-of-5 regtest federation over the installed binaries.
# Run from any checkout; it enters the pinned development shell when needed.
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
    exec nix develop --no-update-lock-file --command bash tests/regtest/run.sh "$@"
fi
lake build btc-policy-node btc-policy-verify node-test
# Private PID, mount and network namespaces: the tmpfs, the ports and every process die with the run.
exec sh tests/node/live-ram.sh --net python3 -I tests/regtest/federation.py .lake/build/bin
