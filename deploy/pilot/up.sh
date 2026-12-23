#!/usr/bin/env bash
# Boot the five guardian VMs of the pilot, their LAN and the desk, with no root at any step.
#
#   deploy/pilot/up.sh [--state-dir DIR] [--bin DIR] [--rust-bin DIR] [--memory MIB] [--cores N]
#                      [--disk MIB]
#
# DIR (default $XDG_STATE_HOME/btc-policy-pilot, else
# ~/.local/state/btc-policy-pilot) receives everything the run changes: the VM disks,
# the disposable SSH key, sockets, PID files, the binaries the VMs run and the desk's folders.
# It must be outside any git checkout. --bin names the folder of the built btc-policy-node,
# btc-policy-operator and btc-policy-verify (default .lake/build/bin of this checkout); they
# are copied into DIR/bin, which every VM mounts read-only. --rust-bin names the folder of a built
# btc-policy-node-rs, copied there too, with btc-policy-operator-rs and btc-policy-verify-rs when
# they are present: drills.py and soak.py --rust-members run it. Its libraries must be in this
# host's /nix/store, the only one the VMs have. --disk sizes each VM's qcow2 root,
# 4096 MiB by default and at most 65536. Use --disk 49152 for public signet with its transaction
# index. The image is thin, so the host pays only for what is written.
#
# Each VM has two NICs. lan0 joins a vde_switch that runs as this user: 10.77.0.10 to
# 10.77.0.14, and the desk at 10.77.0.2. wan0 is QEMU user networking: outbound TCP for
# public signet peers, and SSH from 127.0.0.1:SSH_BASE+i on the host. The desk is a user and
# network namespace whose tap device is plugged into the same switch, so the coordinator,
# the escape wallet and the desk's Bitcoin Core reach the guardians on lan0 as peers do.
# deploy/pilot/desk.sh runs a command inside it.
set -euo pipefail
umask 077
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(cd -- "$here/../.." && pwd)
state=${XDG_STATE_HOME:-$HOME/.local/state}/btc-policy-pilot
bin=$repo/.lake/build/bin
rust_bin=
memory=1536
cores=1
disk=4096
while [ $# -gt 0 ]; do
    case $1 in
        --state-dir) state=$2; shift 2 ;;
        --bin) bin=$2; shift 2 ;;
        --rust-bin)
            [ "$#" -ge 2 ] && [ -n "$2" ] || { echo "--rust-bin requires a directory" >&2; exit 2; }
            rust_bin=$2; shift 2 ;;
        --memory) memory=$2; shift 2 ;;
        --cores) cores=$2; shift 2 ;;
        --disk) disk=$2; shift 2 ;;
        *) echo "usage: $0 [--state-dir DIR] [--bin DIR] [--rust-bin DIR] [--memory MIB] [--cores N] [--disk MIB]" >&2; exit 2 ;;
    esac
done
case $memory in ''|*[!0-9]*) echo "--memory must be MiB" >&2; exit 2 ;; esac
case $cores in 1|2) ;; *) echo "--cores must be 1 or 2" >&2; exit 2 ;; esac
[ "$memory" -le 2048 ] || { echo "--memory is at most 2048 MiB per VM" >&2; exit 2; }
case $disk in ''|0*|*[!0-9]*) echo "--disk must be MiB" >&2; exit 2 ;; esac
[ "${#disk}" -le 5 ] && [ "$disk" -ge 4096 ] && [ "$disk" -le 65536 ] ||
    { echo "--disk is 4096 to 65536 MiB per VM" >&2; exit 2; }
rust_names=(btc-policy-node-rs btc-policy-operator-rs btc-policy-verify-rs)
if [ -n "$rust_bin" ]; then
    [ -f "$rust_bin/btc-policy-node-rs" ] && [ -x "$rust_bin/btc-policy-node-rs" ] ||
        { echo "--rust-bin $rust_bin has no executable btc-policy-node-rs" >&2; exit 2; }
    for name in "${rust_names[@]:1}"; do
        source=$rust_bin/$name
        if [ -e "$source" ] || [ -L "$source" ]; then
            [ -f "$source" ] && [ -x "$source" ] ||
                { echo "--rust-bin $source must be an executable file" >&2; exit 2; }
        fi
    done
fi
state=$(realpath -m -- "$state")
[[ $state =~ ^[a-zA-Z0-9_./+-]+$ ]] ||
    { echo "--state-dir must use letters, digits, dots, underscores, dashes or plus signs" >&2; exit 2; }
parent=$state
while [ ! -d "$parent" ]; do parent=$(dirname -- "$parent"); done
if env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_CEILING_DIRECTORIES \
    git -C "$parent" rev-parse --absolute-git-dir >/dev/null 2>&1; then
    echo "the state directory $state is inside a git checkout" >&2; exit 1
fi
[ "${#state}" -le 82 ] || { echo "--state-dir is too long for the VM monitor sockets" >&2; exit 2; }
busy() {
    echo "$state/up.lock exists: run deploy/pilot/down.sh --state-dir $state first" >&2; exit 1
}
[ ! -e "$state/up.lock" ] || busy
# A disk kept from an earlier run keeps its size: QEMU creates the image only when it is missing.
for i in 0 1 2 3 4; do
    vm=$state/guardian-$i
    [ -e "$vm/disk.qcow2" ] || continue
    kept=$(cat "$vm/disk.mib" 2>/dev/null || echo 4096)
    [ "$kept" = "$disk" ] || {
        echo "guardian-$i keeps a $kept MiB disk: pass --disk $kept, or run down.sh --purge first" >&2; exit 1; }
done
[ -r /dev/kvm ] && [ -w /dev/kvm ] || { echo "/dev/kvm is not usable by this user" >&2; exit 1; }
# Five loopback ports nothing listens on yet: QEMU cannot forward SSH from a taken one.
taken() { local port; for port in $(seq "$1" $(($1 + 4))); do (: < "/dev/tcp/127.0.0.1/$port") 2>/dev/null && return 0; done; return 1; }
ssh_base=${PILOT_SSH_BASE:-}
if [ -z "$ssh_base" ]; then
    for _ in $(seq 20); do ssh_base=$((22000 + RANDOM % 20000)); taken "$ssh_base" || break; done
fi
[[ $ssh_base =~ ^[1-9][0-9]{0,4}$ ]] && [ "$ssh_base" -le 65531 ] ||
    { echo "PILOT_SSH_BASE must leave room for five ports" >&2; exit 2; }
! taken "$ssh_base" || { echo "a port from $ssh_base to $((ssh_base + 4)) is taken on 127.0.0.1" >&2; exit 1; }
mkdir -p "$state"
exec 9< "$state"
flock -n 9 || { echo "another pilot command is running" >&2; exit 1; }
(set -o noclobber; : > "$state/up.lock") 2>/dev/null || busy
trap 'result=$?; flock -u 9; if [ "$result" != 0 ]; then "$here/down.sh" --state-dir "$state"; fi' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

{
    echo "PILOT_SSH_BASE=$ssh_base"
    echo "PILOT_GUEST_MEMORY_MIB=$memory"
    echo "PILOT_GUEST_CORES=$cores"
    echo "PILOT_GUEST_DISK_MIB=$disk"
} > "$state/pilot.env"

# The PID's start time distinguishes it from later processes using the same number.
boot=$(cat /proc/sys/kernel/random/boot_id)
record_identity() {
    local stat
    stat=$(cat "/proc/$(cat "$1")/stat") || return
    local fields
    read -r -a fields <<< "${stat##*) }"
    printf '%s:%s\n' "$boot" "${fields[19]}" > "$1.start"
}

echo "building the VMs and the host tools"
# nix-build names the five links vms, vms-2, .. vms-5.
nix-build "$here/vm.nix" --arg memoryMiB "$memory" --arg cores "$cores" \
    --arg diskMiB "$disk" -A guardians -o "$state/vms" >/dev/null
nix-build "$here/vm.nix" -A tools -o "$state/tools" >/dev/null
tools=$state/tools/bin

install -d -m 0700 "$state/bin" "$state/ssh" "$state/run"
names=(btc-policy-node btc-policy-operator btc-policy-verify)
for name in "${names[@]}"; do
    install -m 0755 -- "$bin/$name" "$state/bin/$name"
done
for name in "${rust_names[@]}"; do
    if [ -n "$rust_bin" ] && [ -e "$rust_bin/$name" ]; then
        if [ ! "$rust_bin/$name" -ef "$state/bin/$name" ]; then
            install -m 0755 -- "$rust_bin/$name" "$state/bin/$name"
        fi
        names+=("$name")
    else
        # A run without --rust-bin keeps none from an earlier one.
        rm -f "$state/bin/$name"
    fi
done
(cd "$state/bin" && sha256sum "${names[@]}" > SHA256SUMS)
if [ ! -e "$state/ssh/id_ed25519" ]; then
    "$tools/ssh-keygen" -q -t ed25519 -N '' -C pilot -f "$state/ssh/id_ed25519"
fi

echo "starting the pilot LAN"
"$tools/vde_switch" --sock "$state/run/lan.ctl" --dirmode 0700 --hub --daemon \
    --pidfile "$state/run/lan.pid" --mgmt "$state/run/lan.mgmt" 9<&-
record_identity "$state/run/lan.pid"
for _ in $(seq 50); do [ -S "$state/run/lan.ctl/ctl" ] && break; sleep 0.1; done
[ -S "$state/run/lan.ctl/ctl" ] || { echo "the LAN switch did not start" >&2; exit 1; }

for i in 0 1 2 3 4; do
    vm=$state/guardian-$i
    install -d -m 0700 "$vm" "$vm/shared" "$vm/tmp"
    install -m 0600 "$state/ssh/id_ed25519.pub" "$vm/shared/authorized_keys"
    echo "$disk" > "$vm/disk.mib"
    echo "booting guardian-$i"
    PILOT_SSH_PORT=$((ssh_base + i)) PILOT_VDE_SOCK=$state/run/lan.ctl \
    NIX_DISK_IMAGE=$vm/disk.qcow2 SHARED_DIR=$vm/shared TMPDIR=$vm/tmp USE_TMPDIR=1 \
    QEMU_OPTS="-machine accel=kvm -display none -daemonize -pidfile $vm/qemu.pid -monitor unix:$vm/monitor.sock,server=on,wait=off -serial file:$vm/console.log -virtfs local,path=$state/bin,security_model=none,readonly=on,mount_tag=pilotbin" \
        "$state/vms$([ "$i" = 0 ] || echo "-$((i + 1))")/bin/run-guardian-$i-vm" > "$vm/qemu.out" 2>&1 9<&- ||
        { echo "guardian-$i did not boot:" >&2; tail -n 20 "$vm/qemu.out" >&2; exit 1; }
    record_identity "$vm/qemu.pid"
done

echo "starting the desk namespace"
# The holder is the namespace: vde_plug2tap, run as root of a new user namespace in a new
# network namespace, plugs the desk's tap into the switch. down.sh stops it by its PID file.
"$tools/setsid" "$tools/unshare" --user --map-root-user --net -- \
    "$tools/vde_plug2tap" --sock "$state/run/lan.ctl" desk0 < /dev/null > "$state/run/desk.out" 2>&1 9<&- &
echo $! > "$state/run/desk.pid"
record_identity "$state/run/desk.pid"
for _ in $(seq 50); do
    "$here/desk.sh" --state-dir "$state" "$tools/ip" link show desk0 >/dev/null 2>&1 && break
    sleep 0.1
done
"$here/desk.sh" --state-dir "$state" "$tools/ip" link set lo up
"$here/desk.sh" --state-dir "$state" "$tools/ip" addr add 10.77.0.2/24 dev desk0
"$here/desk.sh" --state-dir "$state" "$tools/ip" link set desk0 up

echo "waiting for SSH on every guardian"
for i in 0 1 2 3 4; do
    for _ in $(seq 120); do
        if "$here/ssh.sh" --state-dir "$state" "$i" true 2>/dev/null; then break; fi
        sleep 2
    done
    "$here/ssh.sh" --state-dir "$state" "$i" true
done
for i in 0 1 2 3 4; do
    "$here/ssh.sh" --state-dir "$state" "$i" \
        'mkdir -p /pilot/bin && mountpoint -q /pilot/bin || mount -t 9p -o trans=virtio,version=9p2000.L,ro pilotbin /pilot/bin'
done
# Every guardian reaches every other one on lan0, and the desk reaches them all.
for i in 0 1 2 3 4; do
    "$here/desk.sh" --state-dir "$state" "$tools/ping" -c 1 -W 5 "10.77.0.1$i" >/dev/null
    "$here/ssh.sh" --state-dir "$state" "$i" \
        "for j in 0 1 2 3 4; do ping -c 1 -W 5 10.77.0.1\$j >/dev/null || exit 1; done"
done
"$here/status.sh" --state-dir "$state"
