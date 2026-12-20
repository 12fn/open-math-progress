#!/bin/bash
# Full local verification. Use checks/scope ./verify.sh from the project directory.
set -eu
mkdir -p build
export TMPDIR="$PWD/build"
python3 checks/cuts.py certificates/*.txt
g++ -std=c++17 -Wall -Wextra -O3 -fopenmp checks/bfs.cpp -o build/bfs
build/bfs certificates/seed*.txt certificates/degree*.txt
python3 checks/mutate.py
mkdir -p build/replay/certificates
cp generate.py build/replay/generate.py
python3 build/replay/generate.py
diff -ru certificates build/replay/certificates
./lean/check.sh
