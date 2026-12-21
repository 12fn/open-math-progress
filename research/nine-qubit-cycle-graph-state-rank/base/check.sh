#!/usr/bin/env bash
# From the project root. Offline. No files are changed.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
systemd-run --user --scope -q -p MemoryMax=6G python verify.py
systemd-run --user --scope -q -p MemoryMax=6G python mutate.py
if [ -n "${FC:-}" ]; then
  python lean/render.py | cmp - lean/Cases.lean
  systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh lean/Bounds.lean
  systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh lean/Cases.lean
fi
