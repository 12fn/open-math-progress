#!/usr/bin/env bash
# Run from the workspace root under the requested systemd scope.
set -euo pipefail
export TMPDIR=.
g++ -O3 -std=c++17 -o discovery/search discovery/search.cpp
for t in comb balanced; do
  b=0
  if [ "$t" = balanced ]; then b=1; fi
  discovery/search "$b" 12 | tail -n 1 | diff -u "discovery/$t.txt" -
done
python3 discovery/discover.py --check
