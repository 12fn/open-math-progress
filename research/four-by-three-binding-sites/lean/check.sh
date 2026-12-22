#!/bin/bash
# Compiles both Lean files, prints the axioms used, and tests that two damaged files are rejected.
set -eu
cd "$(dirname "$0")"
for f in "2450 Obstruction.lean" "1500 Cases.lean"; do
  set -- $f
  echo "== $2"
  out=$(bash lean.sh -M "$1" "$2" 2>&1) || { echo "$out"; echo "FAIL $2"; exit 1; }
  echo "$out"
  if echo "$out" | grep -q "sorry"; then echo "FAIL $2 uses sorry"; exit 1; fi
done
python3 -B mutate.py
echo "PASS. Both Lean files compile."
