#!/bin/sh
# Run as ./run ./verify.sh from the project root.
set -eu
work=$(mktemp -d ./replay.XXXXXXXX)
trap 'rm -f "$work/truth.bin" "$work/counts.txt"; rmdir "$work"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra -pedantic search.cpp -o search
g++ -std=c++17 -O3 -Wall -Wextra -pedantic check.cpp -o check
./search "$work/truth.bin" > "$work/counts.txt"
cmp "$work/counts.txt" counts.txt
if [ -f truth.bin ]; then cmp "$work/truth.bin" truth.bin; fi
./check counts.txt "$work/truth.bin"
python3 local.py counts.txt "$work/truth.bin"
python3 mutate.py "$work/truth.bin"
