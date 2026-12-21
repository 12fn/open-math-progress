#!/bin/sh
set -eu
exec systemd-run --user --scope -q -p MemoryMax=6G taskset -c 6-9 env OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 "$@"
