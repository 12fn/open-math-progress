#!/bin/bash
set -eu
export TMPDIR="$PWD"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
exec systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 "$@"
