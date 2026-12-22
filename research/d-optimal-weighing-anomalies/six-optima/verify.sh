#!/usr/bin/env bash
# Exhaustive count, certificate check, tests with damaged data, then Lean.
# Optional argument: a folder with the four House of Graphs files, see README.md.
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
work=$(mktemp -d)
trap 'rm -f "$work/count" "$work/mass"; rmdir "$work"' EXIT
if ! command -v g++ > /dev/null; then
  echo "g++ is needed for the exhaustive count." >&2
  exit 1
fi
g++ -O3 -std=c++17 -Wall -Wextra count.cpp -o "$work/count"
"$work/count" > "$work/mass"
cmp "$work/mass" cert/mass.txt
echo "columns: order, classes, bipartite classes, labelled count, least and next eighth trace,"
echo "         index of the winner, its automorphisms, its 8-cycles"
"$PY" -B check.py cert "$work/mass" "$@"
"$PY" -B mutate.py
echo "SIX OPTIMA: ALL NUMBER CHECKS PASSED"
bash lean/check.sh
