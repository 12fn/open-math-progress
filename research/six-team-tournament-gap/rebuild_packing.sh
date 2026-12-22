#!/bin/bash
# Usage: ./rebuild_packing.sh DIR    Writes DIR/packing.txt (30 MB) in under two minutes.
# The search uses floating point. That is harmless: check.cpp tests every line in integers.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"; cd "$1"
g++ -O3 -std=c++17 "$here/search.cpp" -o search
g++ -O3 -std=c++17 -ffp-contract=off "$here/pack.cpp" -o pack
./search 2> search.log > unsorted.txt || { cat search.log; exit 1; }
LC_ALL=C sort unsorted.txt > classes.txt
./pack < classes.txt 2> pack.log || { cat pack.log; exit 1; }
# The tight row has several valid sets of weights. Use the one printed in proof.md.
python3 -B - "$here/sharp-row.txt" <<'PY'
import sys
row = open(sys.argv[1]).read()
lines = open('packing.txt').read().splitlines(True)
at = [i for i, s in enumerate(lines) if s.startswith(row.split()[0] + ' ')]
assert len(at) == 1
lines[at[0]] = row
open('packing.txt', 'w').writelines(lines)
PY
rm -f search pack search.log pack.log unsorted.txt classes.txt
