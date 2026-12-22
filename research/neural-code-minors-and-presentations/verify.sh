#!/bin/bash
# Runs the checks described in README.md. Two steps are optional: one needs a C++ compiler,
# one needs Lean. The script says which steps it skips.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
skipped=""

echo "== Part A: intervals"
python3 -B checks/intervals/check.py
python3 -B checks/intervals/mutate.py
python3 -B checks/intervals/blocks.py

echo "== Part B: presentations"
python3 -B checks/presentations/check.py
python3 -B checks/presentations/mutate.py
python3 -B checks/presentations/generate.py > "$work/lifts.json"
cmp "$work/lifts.json" checks/presentations/lifts.json
echo "lifts.json reproduced byte for byte"

echo "== Part C: deleting a neuron"
python3 -B checks/deletion/check.py
cp -r checks/deletion "$work/deletion"      # mutate.py writes temporary files beside itself
python3 -B "$work/deletion/mutate.py"
python3 -B checks/graph_example.py

echo "== Additions (extensions.md)"
python3 -B checks/small_examples.py
python3 -B checks/strict_lifts.py
python3 -B checks/small_deletions.py
if command -v g++ > /dev/null; then
  g++ -O2 -std=c++17 -o "$work/small_intervals" checks/small_intervals.cpp
  "$work/small_intervals" 7
else
  echo "C++ SKIPPED: no g++ found, so small_intervals.cpp was not run."
  skipped="$skipped the C++ program;"
fi

echo "== Lean"
FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
  skipped="$skipped the Lean proofs;"
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures folder found. Set FC to its place."
  skipped="$skipped the Lean proofs;"
else
  bash lean/check.sh
fi

echo "Not part of this script: small_intervals.cpp with the argument 8, strict_lifts.py with the"
echo "argument 8, checks/deletion/search.py, and the referee programs in audit-opus."
if [ -z "$skipped" ]; then
  echo "ALL CHECKS PASSED"
else
  echo "CHECKS PASSED, but NOT checked:$skipped see the lines marked SKIPPED."
fi
