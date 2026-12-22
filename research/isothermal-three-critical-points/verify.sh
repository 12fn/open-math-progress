#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for check in mutate test_query examples higher_sound; do
    "$py" "checks/$check.py"
done
echo 'SKIP figure readings (require external EPS files).'
if "$py" -c 'import numpy, scipy.optimize, sympy, mpmath' 2>/dev/null; then
    echo 'Running the referee checks (diagnostic output).'
    for check in ref_proof ref_count ref_ext; do
        "$py" "audit-opus/$check.py"
    done
else
    echo 'SKIP optional referee checks (need numpy, scipy, sympy and mpmath).'
fi
bash lean/check.sh
