#!/bin/sh
set -eu
export TMPDIR=.
g++ -std=c++17 -O3 -Wall -Wextra -fopenmp grid.cpp -o grid
