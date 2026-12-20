#!/usr/bin/env bash
# Stop every part of a pilot by the PID files and monitor sockets up.sh recorded, and clear
# its locks and sockets. The disks stay unless --purge is given, which then removes DIR.
#
#   deploy/pilot/down.sh [--state-dir DIR] [--purge]
#
# A process is signalled only when its recorded PID, start time and executable still match.
set -uo pipefail
state=${XDG_STATE_HOME:-$HOME/.local/state}/btc-policy-pilot
purge=no
while [ $# -gt 0 ]; do
    case $1 in
        --state-dir) state=$2; shift 2 ;;
        --purge) purge=yes; shift ;;
        *) echo "usage: $0 [--state-dir DIR] [--purge]" >&2; exit 2 ;;
    esac
done
[ -d "$state" ] || { echo "no pilot state in $state"; exit 0; }
state=$(cd -- "$state" && pwd)
exec 9< "$state"
flock -n 9 || { echo "another pilot command is running" >&2; exit 1; }
[ -e "$state/up.lock" ] || [ -e "$state/pilot.env" ] || { echo "no pilot in $state"; exit 0; }
socat=$state/tools/bin/socat
boot=$(cat /proc/sys/kernel/random/boot_id)

identity() {
    local stat fields
    stat=$(cat "/proc/$1/stat" 2>/dev/null) || return 1
    read -r -a fields <<< "${stat##*) }"
    [ "${fields[0]}" != Z ] && [ "$boot:${fields[19]}" = "$2" ]
}

# stop FILE PROGRAM [MONITOR]: use the recorded monitor when available, then TERM and KILL.
stop() {
    local file=$1 program=$2 monitor=${3:-} pid exe token
    [ -s "$file" ] || return 0
    pid=$(cat "$file")
    exe=
    if [[ $pid =~ ^[1-9][0-9]*$ ]]; then exe=$(readlink "/proc/$pid/exe" 2>/dev/null); fi
    case $exe in
        */"$program" | */".$program-wrapped") ;;
        *) rm -f "$file" "$file.start"; return 0 ;;
    esac
    if [ ! -s "$file.start" ]; then echo "$program $pid has no recorded start time" >&2; return 1; fi
    token=$(cat "$file.start")
    if identity "$pid" "$token"; then
        if [ -S "$monitor" ] && [ -x "$socat" ]; then
            printf 'quit\n' | "$socat" -T 5 - "UNIX-CONNECT:$monitor" >/dev/null 2>&1
        fi
        identity "$pid" "$token" && kill -TERM "$pid" 2>/dev/null
        for _ in $(seq 50); do identity "$pid" "$token" || break; sleep 0.2; done
        identity "$pid" "$token" && kill -KILL "$pid" 2>/dev/null
        for _ in $(seq 25); do identity "$pid" "$token" || break; sleep 0.2; done
        if identity "$pid" "$token"; then echo "$program $pid did not stop" >&2; return 1; fi
    fi
    rm -f "$file" "$file.start"
}

failed=0
for i in 0 1 2 3 4; do
    vm=$state/guardian-$i
    [ -s "$vm/qemu.pid" ] || continue
    if stop "$vm/qemu.pid" "qemu-system-x86_64" "$vm/monitor.sock"; then
        rm -f "$vm/monitor.sock"
        echo "guardian-$i: stopped"
    else
        failed=1
    fi
done
# What the drills started in the desk namespace records its PID under desk/pids.
# Each file is PROGRAM.LABEL.pid.
for file in "$state"/desk/pids/*.pid; do
    [ -e "$file" ] || continue
    name=$(basename "$file")
    stop "$file" "${name%%.*}" || failed=1
done
stop "$state/run/desk.pid" vde_plug2tap || failed=1
stop "$state/run/lan.pid" vde_switch || failed=1
[ "$failed" = 0 ] || { echo "pilot: something did not stop" >&2; exit 1; }
rm -rf "$state/run" "$state"/guardian-*/tmp
rm -f "$state/up.lock"
echo "pilot stopped"
if [ "$purge" = yes ]; then
    if [ -d "$state/soak" ]; then
        ram=$(stat -c '%d-%i' -- "$state/soak") || exit 1
        rm -rf "/dev/shm/btc-policy-soak-$ram" || exit 1
    fi
    # Only what up.sh and the drills create, then the folder itself once it is empty.
    rm -rf "$state"/guardian-[0-4] "$state/bin" "$state/ssh" "$state/desk" "$state/soak" "$state/tools" "$state"/vms \
        "$state"/vms-[2-5]
    rm -f "$state/pilot.env"
    rmdir "$state" && echo "removed $state"
fi
