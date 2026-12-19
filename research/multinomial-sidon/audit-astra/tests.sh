#!/bin/bash
set -eu
export TMPDIR="$PWD"
g++ -std=c++17 -O3 -mcpu=native replay/check_upper.cpp -o serial
g++ -std=c++17 -O3 -mcpu=native -pthread replay/check_parallel.cpp -o parallel
python3 -B small.py
