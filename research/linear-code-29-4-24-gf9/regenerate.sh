#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d ./regen.XXXXXX)
trap 'rm "$work"/* && rmdir "$work"' EXIT
g++ -std=c++17 -O3 search/emit.cpp -o "$work/emit"
python3 search/make.py "$work/emit" > "$work/plane.txt"
cmp cert/plane.txt "$work/plane.txt"
python3 search/witness.py "$work/generator.txt"
cmp cert/generator.txt "$work/generator.txt"
echo 'Both certificates reproduced byte for byte.'
