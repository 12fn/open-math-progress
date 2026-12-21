#!/bin/bash
# Invoke as ./run bash discovery/replay.sh from the project root.
set -euo pipefail
work=$(mktemp -d .replay.XXXXXXXX)
trap 'rm -f "$work/find" "$work/new.txt"; rmdir "$work"' EXIT
export TMPDIR="$work"
g++ -O3 -std=c++17 discovery/find.cpp -o "$work/find"
"$work/find" | python3 discovery/tree.py > "$work/new.txt"
python3 check.py "$work/new.txt"
python3 direct.py "$work/new.txt"
cmp certificate.txt "$work/new.txt"
echo "Reproduced certificate.txt byte for byte."
