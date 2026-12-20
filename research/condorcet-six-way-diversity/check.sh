#!/usr/bin/env bash
set -euo pipefail
mkdir -p work
export TMPDIR="$PWD/work"
g++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic check_upper.cpp -o work/check_upper
python3 mutate.py
