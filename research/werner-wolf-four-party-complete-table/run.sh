#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
exec systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 "$@"
