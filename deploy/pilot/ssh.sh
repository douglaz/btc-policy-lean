#!/usr/bin/env bash
# Run a command on one guardian VM as root over the disposable key of the run.
#
#   deploy/pilot/ssh.sh --state-dir DIR [--lan] INDEX [COMMAND...]
#
# From the host it goes to 127.0.0.1:SSH_BASE+INDEX on wan0. With --lan it goes to
# 10.77.0.1INDEX on lan0, which is how the desk namespace reaches the guardians.
set -euo pipefail
state=${XDG_STATE_HOME:-$HOME/.local/state}/btc-policy-pilot
lan=no
while [ $# -gt 0 ]; do
    case $1 in
        --state-dir) state=$2; shift 2 ;;
        --lan) lan=yes; shift ;;
        *) break ;;
    esac
done
[ $# -ge 1 ] || { echo "usage: $0 --state-dir DIR [--lan] INDEX [COMMAND...]" >&2; exit 2; }
index=$1; shift
case $index in [0-4]) ;; *) echo "INDEX is 0 to 4" >&2; exit 2 ;; esac
. "$state/pilot.env"
if [ "$lan" = yes ]; then host=10.77.0.1$index port=22; else host=127.0.0.1 port=$((PILOT_SSH_BASE + index)); fi
exec "$state/tools/bin/ssh" -F /dev/null -i "$state/ssh/id_ed25519" -p "$port" \
    -o IdentitiesOnly=yes -o StrictHostKeyChecking=accept-new \
    -o UserKnownHostsFile="$state/ssh/known_hosts-$lan" -o ConnectTimeout=10 -o BatchMode=yes \
    -o ServerAliveInterval=15 -o LogLevel=ERROR "root@$host" "$@"
