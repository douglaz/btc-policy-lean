#!/usr/bin/env bash
# Run a command in the desk namespace of a running pilot: the coordinator's place on lan0, at
# 10.77.0.2. The command runs as root of the namespace's own user namespace, which is this
# user outside it.
#
#   deploy/pilot/desk.sh --state-dir DIR COMMAND...
set -euo pipefail
state=${XDG_STATE_HOME:-$HOME/.local/state}/btc-policy-pilot
if [ "${1:-}" = --state-dir ]; then state=$2; shift 2; fi
[ $# -ge 1 ] || { echo "usage: $0 --state-dir DIR COMMAND..." >&2; exit 2; }
exec "$state/tools/bin/nsenter" --target "$(cat "$state/run/desk.pid")" --user --net --preserve-credentials -- "$@"
