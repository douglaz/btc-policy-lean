#!/usr/bin/env bash
# Cumulative revision-5 3-of-5 regtest journey over the installed binaries.
# Run from any checkout; it enters the pinned development shell when needed.
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
    exec nix develop --no-update-lock-file --command bash tests/node/journey.sh "$@"
fi
lake build btc-policy-node btc-policy-verify btc-policy-operator
bin=.lake/build/bin
# A private PID, mount and network namespace: its tmpfs and every process die with the journey, and no
# other program takes a port that it drew.
exec sh tests/node/live-ram.sh --net python3 -I tests/node/journey.py "$bin"
