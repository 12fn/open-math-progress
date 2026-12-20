#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
work=$(mktemp -d ./replay.XXXXXX)
trap 'rm "$work/leaves" && rmdir "$work"' EXIT
g++ -std=c++17 -O3 check/leaves.cpp -o "$work/leaves"
python3 check/code.py cert/generator.txt
python3 check/plane.py cert/plane.txt "$work/leaves"
python3 check/mutate.py "$work/leaves"
