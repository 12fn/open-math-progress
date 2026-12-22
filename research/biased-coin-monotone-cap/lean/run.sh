#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_PATH="$PWD"
for d in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
export LEAN_NUM_THREADS=1
if [ "$#" -gt 0 ]; then exec lean -j1 "$@"; fi
lean --version
for m in Inward Cap Table Refutation Example; do
  echo "Checking $m.lean"
  lean -s65536 -j1 -o "$m.olean" "$m.lean"
done
