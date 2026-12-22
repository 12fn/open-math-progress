#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python_bin=${PYTHON:-python3}
"$python_bin" -c 'import sys
if sys.version_info < (3, 10):
    raise SystemExit("Python 3.10 or later required")'
"$python_bin" checks/bounds.py
"$python_bin" checks/threshold_bounds.py
(
    cd checks
    "$python_bin" check.py | cmp - checks.txt
    echo "All 55 interval certificates match checks.txt (49 Newtonian, 6 logarithmic)"
    "$python_bin" coverage.py
    "$python_bin" example.py | cmp - ../example.svg
    echo "20-body diagram matches record 8"
)
if "$python_bin" -c 'import importlib.util, sys; sys.exit(importlib.util.find_spec("mpmath") is None)'; then
    "$python_bin" checks/circular.py
    "$python_bin" audit-opus/threshold.py | awk '/ALL OK/{n++} END {if(n!=4) exit 1}'
    echo "Referee calculation passes all four thresholds (mpmath)"
else
    echo "Skipping numerical quadrature and the optional referee calculation (mpmath missing)"
fi
echo "No Lean files here. The earlier fourteen-body proof is separate."
