#!/usr/bin/env bash
# Runs the quick checks from this folder. No network. Needs Python 3.
# sympy, networkx and mpmath are optional. Lean is a separate script: bash lean/run.sh
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
skipped=""
echo "== the 66 angles of the icosahedron, and the figure"
"$PY" -B checks/draw_icosahedron.py | diff icosahedron.svg - && echo "figure as published"
echo "== finite steps of Theorems 1 and 2"
"$PY" -B checks/check_all.py checks/certificate.json
echo "== altered certificates must be rejected"
"$PY" -B checks/mutation_test.py | tail -n 1
echo "== thirteen bonds, arithmetic"
"$PY" -B checks/check_thirteen.py
echo "== sixteen bonds, vertices of the dodecahedron"
"$PY" -B checks/check_dodecahedron.py
echo "== altered versions of the last two must be rejected"
"$PY" -B checks/mutation_test_extra.py | tail -n 1
echo "== the six sets of six points with two angles"
if "$PY" -c 'import sympy, networkx, mpmath' 2> /dev/null; then
  "$PY" -B checks/compare_sets.py
else
  echo "SKIPPED: sympy, networkx or mpmath is missing. That the list of six sets is complete was NOT checked."
  skipped="the classification of six-point sets, "
fi
echo "PYTHON CHECKS PASSED. Skipped here: ${skipped}the Lean files (run: bash lean/run.sh)"
