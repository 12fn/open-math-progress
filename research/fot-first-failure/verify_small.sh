#!/bin/bash
set -eu
export TMPDIR="$PWD"
python3 -B check_small.py
for file in check_six tight; do
    g++ -O3 -std=c++20 -Wall -Wextra -o "$file" "$file.cpp"
done
for p in 013333 022333 112333 122233 222223; do
    ./check_six "$p" 500000
done
for spec in 111:0 0222:1 1122:0 1122:2 12223:0 12223:1 12223:4 22222:0; do
    ./tight "${spec%:*}" 100000 "${spec#*:}"
done
