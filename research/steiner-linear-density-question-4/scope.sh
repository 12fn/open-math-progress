#!/bin/bash
set -eu
ulimit -f 4600
ulimit -c 0
export TMPDIR="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exec systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 "$@"
