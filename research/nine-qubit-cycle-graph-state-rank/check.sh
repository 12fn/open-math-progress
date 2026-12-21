#!/usr/bin/env bash
set -euo pipefail
export TMPDIR="$PWD"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export FC="${FC-"$HOME/lean/formal-conjectures"}"
systemd-run --user --scope -q -p MemoryMax=8G python3 verify.py
systemd-run --user --scope -q -p MemoryMax=8G python3 supports.py
systemd-run --user --scope -q -p MemoryMax=8G python3 zsupports.py
systemd-run --user --scope -q -p MemoryMax=8G python3 ztrace.py
if [[ -n "$FC" ]]; then
  export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
  export LEAN_PATH=.
  for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$d"
  done
  systemd-run --user --scope -q -p MemoryMax=8G lean -j2 -DwarningAsError=true Bounds.lean
fi
