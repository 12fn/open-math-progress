#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python_bin=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
(
    cd checks
    "$python_bin" check.py
    "$python_bin" parallel.py
    "$python_bin" mutate.py
)
has_module() {
    "$python_bin" -c 'from importlib.util import find_spec
import sys
sys.exit(find_spec(sys.argv[1]) is None)' "$1"
}
if has_module sympy; then
    "$python_bin" checks/independent.py
    (
        cd audit-opus
        "$python_bin" check_moments.py
        "$python_bin" check_reversible.py
        if has_module numpy && has_module scipy; then
            "$python_bin" check_classes.py
        else
            echo "SKIP: referee reset, ring and simulation program needs NumPy and SciPy"
        fi
    )
else
    echo "SKIP: independent symbolic checks and all three referee programs need SymPy"
fi
bash lean/check.sh
echo "All enabled checks passed."
