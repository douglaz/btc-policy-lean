#!/usr/bin/env bash
# 3-of-5 regtest federation on five network-separated hosts over TLS 1.3, with a wire capture.
# Run from any checkout; it enters the pinned development shell when needed.
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
    exec nix develop --no-update-lock-file --command bash tests/regtest/multihost.sh "$@"
fi
lake build btc-policy-node btc-policy-operator btc-policy-verify node-test
# Private PID, mount and network namespaces: the bridge, the hosts, the tmpfs and every process
# die with the run.
exec sh tests/node/live-ram.sh --net python3 -I tests/regtest/multihost.py .lake/build/bin
