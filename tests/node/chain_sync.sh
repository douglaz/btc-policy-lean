#!/usr/bin/env bash
# Long chain operations of the guardians and the operator against a real Bitcoin Core whose
# replies a proxy delays, holds and drops. The guardians run in the test binary with scaled limits.
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
    exec nix develop --no-update-lock-file --command bash tests/node/chain_sync.sh "$@"
fi
lake build btc-policy-node btc-policy-operator node-test
# A private PID, mount and network namespace: every process and file dies with the run.
exec sh tests/node/live-ram.sh --net python3 -I tests/node/chain_sync.py .lake/build/bin
