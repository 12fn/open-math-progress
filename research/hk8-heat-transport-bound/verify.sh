#!/usr/bin/env bash
# Runs the checks, see README.md. Needs Python 3. Skips what needs sympy or Lean if these are missing.
set -euo pipefail
cd "$(dirname "$0")"
PYTHON="${PYTHON:-python3}"
export FC="${FC:-$HOME/lean/formal-conjectures}"
skipped=""
"$PYTHON" -B checks/check_certificates.py
"$PYTHON" -B checks/mutation_test.py
"$PYTHON" -B checks/check_no_radical_formula.py
"$PYTHON" -B checks/other_regimes.py
if "$PYTHON" -c 'import sympy' 2> /dev/null; then
  "$PYTHON" -B checks/check_identities.py
  "$PYTHON" -B checks/cubic_sectors.py
else
  echo "SKIPPED: sympy is missing, so check_identities.py and cubic_sectors.py were not run."
  skipped="yes"
fi
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/HK8.lean; then
  echo "The Lean file uses a forbidden word." >&2
  exit 1
fi
if ! command -v lake > /dev/null; then
  echo "SKIPPED: lake is not on the path, so the Lean file was not checked."
  skipped="yes"
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "SKIPPED: no Lean checkout found, so the Lean file was not checked. Set FC to its place."
  skipped="yes"
else
  output=$(sh lean/check.sh 2>&1) || { echo "$output"; exit 1; }
  echo "$output"
  expected=$(for t in main regime_iff third_regime; do
    echo "'HK8.$t' depends on axioms: [propext, Classical.choice, Quot.sound]"
  done)
  if [ "$output" != "$expected" ]; then
    echo "Unexpected Lean output." >&2
    exit 1
  fi
fi
if [ -n "$skipped" ]; then echo "PASSED, but some checks were skipped, see above."; else echo "ALL CHECKS PASSED"; fi
