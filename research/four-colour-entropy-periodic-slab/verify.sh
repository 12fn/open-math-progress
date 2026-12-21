#!/bin/sh
set -eu
for p in check_free check_diag; do
    g++ -std=c++17 -O3 -fopenmp -Wall -Wextra "$p.cpp" -o "$p"
    "./$p"
done
python3 check_numbers.py
python3 mutate.py
