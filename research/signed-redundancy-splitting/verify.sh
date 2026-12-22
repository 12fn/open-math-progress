#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1
"$python" checks/check.py
"$python" checks/mutate.py
"$python" checks/alternative.py
"$python" checks/jump.py
if "$python" -c 'import numpy, scipy.optimize' 2>/dev/null; then
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 "$python" checks/refit.py
else
    echo 'SKIP numerical refit by the referee (needs NumPy and SciPy)'
fi
bash lean/run.sh
