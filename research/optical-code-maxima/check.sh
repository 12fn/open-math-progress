#!/usr/bin/env bash
# Standalone checks. Nothing here uses the discovery code or a solver.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp
export TMPDIR="$PWD/tmp"
python3 -B check/lower.py
python3 -B check/tree.py
python3 -B check/mutate.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic check/upper.cpp -o tmp/upper
tmp/upper
