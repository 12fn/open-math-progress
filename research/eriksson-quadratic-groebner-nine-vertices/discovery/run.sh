#!/usr/bin/env bash
set -euo pipefail
work=$(mktemp -d discovery/replay.XXXXXX)
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$PWD/$work"
ulimit -c 0
ulimit -f 4800
g++ -std=c++17 -march=native -O3 discovery/search.cpp -o "$work/search"
# Try the recorded seeds on each configuration. Keep only the last best.
"$work/search" 0 12 | tail -n1 >"$work/comb"
cmp discovery/comb.txt "$work/comb"
"$work/search" 1 14 | tail -n1 >"$work/fork"
cmp discovery/fork.txt "$work/fork"
"$work/search" 2 12 | tail -n1 | cut -d' ' -f2- >"$work/near"
cmp discovery/near.txt "$work/near"
"$work/search" 2 12 refine <"$work/near" | tail -n1 >"$work/split"
cmp discovery/split.txt "$work/split"
echo "All four search vectors reproduced."
python3 -B discovery/discover.py --check
