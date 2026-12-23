#!/usr/bin/env bash
# Runs the checks from this folder. No network needed. Options: PYTHON, CXX.
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"; CXX="${CXX:-g++}"; skipped=()
export PYTHONDONTWRITEBYTECODE=1
echo "== Theorems A and B: inequalities, designs, graphs (about 80 s)"; "$PY" checks/check.py
echo "== Altered certificates must be rejected"; "$PY" checks/mutate.py
echo "== Theorem E: six inequalities, altered versions, random designs"; "$PY" checks/theorem_e.py
echo "== Tests of the lemmas on graphs with one 4-cycle and on perturbed designs"; "$PY" checks/sanity.py
echo "== Examples for CONJECTURES.md"; "$PY" checks/block_inequality.py
echo "== Referee: uniqueness of the graph"
if command -v "$CXX" > /dev/null; then
  tmp=$(mktemp -d); trap 'rm -f "$tmp/unique"; rmdir "$tmp"' EXIT
  "$CXX" -O2 -std=c++17 -o "$tmp/unique" audit-opus/programs/ref_unique.cpp
  out=$("$tmp/unique"); echo "$out"
  [ "$(grep -c 'isomorphism classes 1, pentagons: 144(x720)' <<< "$out")" = 2 ] || { echo "UNEXPECTED OUTPUT"; exit 1; }
else skipped+=("ref_unique.cpp (no C++ compiler)"); fi
echo "== Referee: inequalities with another program"
if "$PY" -c 'import sympy, mpmath' 2> /dev/null; then "$PY" audit-opus/programs/ref_analytic.py
else skipped+=("ref_analytic.py (needs sympy and mpmath)"); fi
echo "== Referee: numerical tests"
if "$PY" -c 'import numpy, networkx' 2> /dev/null; then (cd audit-opus/programs && "$PY" ref_numeric.py)
else skipped+=("ref_numeric.py (needs numpy and networkx)"); fi
skipped+=("ref_objects.py (needs the text of the source paper)" "ext_all_designs.py (theorem_e.py covers it)")
for x in "${skipped[@]}"; do echo "SKIPPED: $x"; done
echo "Nothing here is in Lean."
echo "ALL CHECKS THAT RAN PASSED"
