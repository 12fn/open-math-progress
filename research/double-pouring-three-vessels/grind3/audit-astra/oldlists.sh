#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR=$PWD
g++ -std=c++20 -Wall -O3 -pthread ../../grind2/check_chains.cpp -o submitted-G
cat ../../grind2/{chains,more,last}.txt | ./submitted-G --band >lists
