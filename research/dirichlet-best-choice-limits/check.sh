#!/usr/bin/env bash
set -euo pipefail
export TMPDIR=. OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
exe=$(mktemp ./checker.XXXXXX)
trap 'rm -f -- "$exe"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra bounds.cpp -o "$exe"
python3 -B tables.py "$@" | "$exe"
