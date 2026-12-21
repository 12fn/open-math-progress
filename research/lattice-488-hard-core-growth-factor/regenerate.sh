#!/usr/bin/env bash
# Regenerate in an isolated directory, compare with supplied files, leave them untouched.
set -eu
work=$(mktemp -d ./replay.XXXXXXXX)
export TMPDIR="$work"
mkdir "$work/cert"
g++ -std=c++17 -Wall -O3 search.cpp -o "$work/search"
(
  cd "$work"
  python3 ../table.py
  ./search 22
  ./search 24
)
for path in cert/free.txt cert/w*.txt; do
    cmp "$path" "$work/$path"
done
echo "Counts and vector chunks reproduced byte for byte"
for path in "$work"/cert/*.txt "$work/search"; do unlink "$path"; done
rmdir "$work/cert" "$work"
