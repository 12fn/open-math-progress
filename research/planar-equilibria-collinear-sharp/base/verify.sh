#!/usr/bin/env bash
# Invoked in the project root. All verification runs sequentially in one scope.
set -euo pipefail
export FC="${FC:-$HOME/lean/formal-conjectures}"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
exec systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash -eu -o pipefail -c '
  ulimit -f 4600
  python3 -B checks/saturate.py
  python3 -B checks/norm.py
  bash lean/run.sh
'
