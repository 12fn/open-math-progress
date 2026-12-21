#!/bin/bash
# Run in this directory via ./scope bash run.sh
set -eu
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD"
g++ -std=c++17 -O3 -Wall transfer.cpp -l:libgmp.so.10 -o transfer
mkdir -p data
python3 -B nodes.py
python3 -B verify.py
python3 -B crosscheck.py
bash lean.sh
