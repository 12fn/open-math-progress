#!/bin/sh
# Run here with a C++17 compiler supporting OpenMP and GCC atomic builtins.
set -eu
export TMPDIR=.
for name in search verify; do
    "${CXX:-g++}" -O3 -march=native -fopenmp -std=c++17 -Wall -Wextra "$name.cpp" -o "$name"
done
