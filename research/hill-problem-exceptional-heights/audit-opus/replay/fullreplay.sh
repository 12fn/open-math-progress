#!/bin/bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD"
date
g++ -std=c++17 -O3 -Wall transfer.cpp -l:libgmp.so.10 -o transfer
python3 -B nodes.py
date
python3 -B verify.py
python3 -B crosscheck.py
date
