#!/bin/bash
# Run from any directory. All generated files stay beside the sources.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=4 OMP_THREAD_LIMIT=4
ulimit -v 11000000
python3 check.py
g++ -std=c++20 -O3 -march=native -Wall -Wextra -fopenmp verify.cpp -o verify
python3 mutation.py
./lean/run.sh
./verify
