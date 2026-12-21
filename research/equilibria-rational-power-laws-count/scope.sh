#!/usr/bin/env bash
set -euo pipefail
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
ulimit -f 4500
exec systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 "$@"
