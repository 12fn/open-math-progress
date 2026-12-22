#!/bin/bash
# Runs a command with a 4 GB memory cap (Linux with systemd), no bytecode files.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
ulimit -f 4800
exec systemd-run --user --scope -q -p MemoryMax=4G taskset -c 0-3 "$@"
