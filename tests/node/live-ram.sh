#!/bin/sh
set -eu

# The private mount disappears when the PID namespace loses its init process.
# A leading --net also gives the run a private network namespace.
net=
if [ "${1:-}" = --net ]; then net=--net; shift; fi
exec unshare --user --map-root-user --mount --propagation private $net \
    --pid --fork --kill-child --forward-signals --mount-proc sh -eu -c '
        trap "exit 143" TERM
        trap "exit 130" INT
        mount -t tmpfs -o mode=0700,nodev,nosuid tmpfs /dev/shm
        exec "$@"
    ' sh "$@"
