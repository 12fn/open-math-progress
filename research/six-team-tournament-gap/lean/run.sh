#!/bin/bash
# FC is a built checkout of github.com/google-deepmind/formal-conjectures (Lean 4.33.1).
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
if ! command -v lean > /dev/null || [ ! -f "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: needs lean (elan) on PATH and FC, see README.md"
  exit 0
fi
ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export ELAN_TOOLCHAIN
export LEAN_NUM_THREADS=1
export LEAN_PATH=.
for dep in "$FC"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
for f in Witness Basis Guarantee; do
  out=$(lean -j1 $f.lean 2>&1) || { echo "$out"; echo "FAIL $f"; exit 1; }
  echo "$out"
  if echo "$out" | grep -q "sorry"; then echo "FAIL $f uses sorry"; exit 1; fi
done
