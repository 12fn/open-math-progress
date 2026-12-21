#!/usr/bin/env bash
# From the task root: systemd-run --user --scope -q -p MemoryMax=6G bash replay.sh
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 check.py
python3 mutate.py
python3 generate.py --compare
(cd lean && bash run.sh)
