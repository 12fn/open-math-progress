#!/usr/bin/env bash
# Runs the checks. Needs no network. See README.md for what each step needs.
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
export CXX="${CXX:-g++}"
export FC="${FC:-$HOME/lean/formal-conjectures}"
skipped=()

have() { "$PY" -B -c "import $1" 2> /dev/null; }

echo "== Theorem 1, exact"
"$PY" -B checks/verify30.py
echo "== Theorem 2, exact"
"$PY" -B checks/verify.py
echo "== Damaged certificates and altered checkers"
"$PY" -B checks/mutate.py

echo "== Certified examples for the second clause"
if command -v "$CXX" > /dev/null; then
  "$PY" -B checks/enclosure.py
else
  echo "SKIPPED: no C++ compiler. Set CXX."
  skipped+=("checks/enclosure.py")
fi

echo "== First referee's interval program"
if have mpmath; then
  output=$("$PY" -B audit-opus/critical_interval_check.py 500 1154 1000)
  echo "$output"
  # This program prints its verdict but does not set an exit code.
  if [[ "$output" != *" OK" ]]; then echo "FAILED" >&2; exit 1; fi
else
  echo "SKIPPED: the Python package mpmath is missing."
  skipped+=("audit-opus/critical_interval_check.py")
fi

echo "== Separate floating-point check"
if have numpy && have scipy; then
  "$PY" -B checks/critical_points.py
else
  echo "SKIPPED: the Python packages numpy and scipy are needed."
  skipped+=("checks/critical_points.py")
fi

echo "== Lean"
if ! command -v lean > /dev/null; then
  echo "SKIPPED: lean is not on the path."
  skipped+=("lean/run.py")
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "SKIPPED: no formal-conjectures checkout found. Set FC to its place."
  skipped+=("lean/run.py")
else
  "$PY" -B lean/run.py
fi

if [ ${#skipped[@]} -gt 0 ]; then
  echo "THE CHECKS THAT RAN PASSED. NOT RUN: ${skipped[*]}"
else
  echo "ALL CHECKS PASSED"
fi
