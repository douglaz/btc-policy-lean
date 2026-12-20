#!/usr/bin/env bash
# Paired Normal-vs-Duress F22 timing and wire-byte audit over the installed binaries.
# Run from any checkout; it enters the pinned development shell when needed.
# F22_TRANSPORT picks the manifest form: mtls (default) runs five network-separated signers
# over TLS 1.3, loopback the plaintext loopback form.
# F22_PAIRS (default 30) and F22_PRODUCTION_PAIRS (default 2) set the pair counts;
# F22_SERIES=production runs the series at production Argon2id cost; F22_RAW_OUT names the
# raw measurement file (default: a new temporary file).
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
    exec nix develop --no-update-lock-file --command bash tests/regtest/f22.sh "$@"
fi
lake build btc-policy-node btc-policy-verify
# Private PID, mount and network namespaces: the audit sniffs only its own links, and the
# tmpfs, the ports and every process die with the run.
exec sh tests/node/live-ram.sh --net python3 -I tests/regtest/f22_audit.py .lake/build/bin
