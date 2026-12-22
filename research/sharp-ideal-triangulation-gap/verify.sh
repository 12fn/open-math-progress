#!/bin/bash
# Runs the checks in a temporary copy, so nothing is written into this folder.
#
#   bash verify.sh
#
# Always run: the proof, the knots, the extra tests, and Lean. Lean needs a
# formal-conjectures checkout with a built Mathlib in $FC (see lean/check.sh).
# Run only if the tools are found: the referee's C++ search (g++), and the
# cross-check with python-flint and database_knotinfo. PYTHON names the
# interpreter that has these packages. EARLIER is the folder of the earlier
# result, by default ../ideal-triangulation-volume-gap.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
PYTHON="${PYTHON:-python3}"
EARLIER="$(realpath -m "${EARLIER:-../ideal-triangulation-volume-gap}")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp -r . "$work/copy"
cd "$work/copy"
skipped=""

echo "== The gap theorem"
python3 -B check.py
echo "== The 32 changed knot rows"
python3 -B knots.py
echo "== Second method for circuits and starting stars, and damaged inputs"
python3 -B audit.py
echo "== The referee's damaged inputs"
cp audit-opus/corrupt.py .
python3 -B corrupt.py | tee "$work/corrupt.log"
# The one accepted change moves an angle that the program recomputes anyway.
test "$(grep -c '^rejected' "$work/corrupt.log")" = 15
test "$(grep '^ACCEPTED' "$work/corrupt.log")" = "ACCEPTED changes.json: angle moved"

if command -v g++ >/dev/null; then
  echo "== The referee's independent search (double precision)"
  g++ -O2 -std=c++17 extension/enumerate.cpp -o "$work/enumerate"
  for order in 1 2; do
    "$work/enumerate" 0.088167 o strip - 40 "$order" > "$work/search.log"
    grep '^nodes' "$work/search.log"
    test "$(grep '^SURV' "$work/search.log" | cut -d' ' -f1-4)" = "SURVIVOR n=10 dual=0.088166988191 orientable"
  done
else
  skipped="$skipped referee-search"
fi

if "$PYTHON" -c 'import flint' 2>/dev/null; then
  echo "== The referee's inequalities in ball arithmetic"
  "$PYTHON" -B audit-opus/leafcheck.py audit-opus/cert-0.088167-o-1.txt.xz:0.088167 audit-opus/cert-0.088167-o-2.txt.xz:0.088167
  if "$PYTHON" -c 'import database_knotinfo' 2>/dev/null && [ -d "$EARLIER" ]; then
    echo "== Second evaluation of our inequalities, and the earlier table"
    "$PYTHON" -B crosscheck.py "$EARLIER"
  else
    skipped="$skipped crosscheck"
  fi
else
  skipped="$skipped ball-arithmetic crosscheck"
fi

echo "== Lean"
bash lean/check.sh

if [ -n "$skipped" ]; then echo "Skipped, tools not found:$skipped"; fi
echo "ALL CHECKS PASSED"
