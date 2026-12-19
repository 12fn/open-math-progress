#!/bin/bash
set -eu
export TMPDIR="$PWD"
python3 -B enumerate.py 17 18 19 20
g++ -std=c++17 -O2 dump.cpp -o dump
for n in 17 18 19 20; do
    ./dump "$n" > "supplied$n"
    cmp "values$n" "supplied$n"
    echo "n=$n identical lists"
done
