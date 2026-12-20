#!/bin/bash
# Reproduce the witness in the specific subtree identified after discovery.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ${1:-} != --inside-scope ]]; then
  exec ./scope bash search/replay.sh --inside-scope
fi
out=$(mktemp -d "$TMPDIR/replay.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
g++ -std=c++20 -O3 -march=native -Wall search/find.cpp -o "$out/find"
"$out/find" certificates/strips 263 | tee "$out/output"
tail -n 13 "$out/output" | cmp - certificates/13.grid
echo 'Search replay matched the witness.'
