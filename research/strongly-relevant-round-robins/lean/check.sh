#!/bin/bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_PATH="$FC/.lake/build/lib/lean"
for dir in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
 export LEAN_PATH="$LEAN_PATH:$dir"
done
export LEAN_NUM_THREADS=1
lean -j1 Span.lean
lean -j1 Comparison.lean
