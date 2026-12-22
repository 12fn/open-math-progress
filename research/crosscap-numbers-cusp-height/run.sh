#!/bin/sh
# Every check except the Lean files and the comparison with downloaded data.
# Usage: ./run.sh          (set PYTHON to use another interpreter)
set -eu
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -std=c++17 -O3 states.cpp -o states
$PYTHON check_two_knots.py
$PYTHON mutate_two_knots.py
$PYTHON check.py
$PYTHON check_report.py
$PYTHON mutate.py
$PYTHON pairs.py
$PYTHON tables.py
