#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 check.py
python3 ingredients.py
python3 examples.py
export TMPDIR="$PWD"
c++ -std=c++17 -O3 -Wall -Wextra exclude.cpp -o exclude
python3 obstructions.py
