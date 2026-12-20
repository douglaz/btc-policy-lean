#!/usr/bin/env bash
# One line per part of a running pilot, and exit 0 only when all of it is up.
#
#   deploy/pilot/status.sh [--state-dir DIR]
set -uo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
state=${XDG_STATE_HOME:-$HOME/.local/state}/btc-policy-pilot
if [ "${1:-}" = --state-dir ]; then state=$2; shift 2; fi
[ -e "$state/pilot.env" ] || { echo "no pilot in $state"; exit 1; }
. "$state/pilot.env"
tools=$state/tools/bin
ok=0
alive() { [ -s "$1" ] && kill -0 "$(cat "$1")" 2>/dev/null; }
monitor() { printf '%s\n' "$2" | "$tools/socat" -T 5 - "UNIX-CONNECT:$1" 2>/dev/null | tr -d '\r'; }
if alive "$state/run/lan.pid"; then echo "lan: switch running"; else echo "lan: DOWN"; ok=1; fi
if alive "$state/run/desk.pid"; then echo "desk: namespace running at 10.77.0.2"; else echo "desk: DOWN"; ok=1; fi
for i in 0 1 2 3 4; do
    vm=$state/guardian-$i
    if ! alive "$vm/qemu.pid"; then echo "guardian-$i: DOWN"; ok=1; continue; fi
    run=$(monitor "$vm/monitor.sock" "info status" | grep -o 'VM status: [a-z-]*' || true)
    kvm=$(monitor "$vm/monitor.sock" "info kvm" | grep -o 'kvm support: [a-z]*' || true)
    if [ "$kvm" != "kvm support: enabled" ] || [ "$run" != "VM status: running" ]; then
        echo "guardian-$i: ${run:-VM status: unknown}, ${kvm:-KVM status unknown}"
        ok=1
        continue
    fi
    up=$("$here/ssh.sh" --state-dir "$state" "$i" 'cut -d" " -f1 /proc/uptime; ip -4 -br addr show lan0' 2>/dev/null | tr '\n' ' ')
    free=$("$here/ssh.sh" --state-dir "$state" "$i" 'df -m --output=avail / | tail -n 1' 2>/dev/null | tr -d ' ')
    if [ -n "$up" ]; then
        echo "guardian-$i: $run, $kvm, ssh 127.0.0.1:$((PILOT_SSH_BASE + i)), uptime/lan0 $up, / free ${free:-?} MiB"
    else
        echo "guardian-$i: ${run:-VM status: unknown}, SSH NOT ANSWERING"; ok=1
    fi
done
echo "guest memory: 5 x ${PILOT_GUEST_MEMORY_MIB} MiB = $((5 * PILOT_GUEST_MEMORY_MIB)) MiB, ${PILOT_GUEST_CORES} vCPU each"
echo "guest disk: 5 x ${PILOT_GUEST_DISK_MIB:-4096} MiB thin qcow2 roots"
exit $ok
