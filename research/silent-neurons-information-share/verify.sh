#!/usr/bin/env bash
# Runs the checks, see README.md. Needs Python 3. No network.
# Optional: mpmath (two more programs), Lean 4 with Mathlib (set FC to a project that has it).
# Exit status: 0 all passed, 77 Lean not run and everything else passed, 1 failed.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=          # some checks rely on assert
PY=${PYTHON:-python3}

echo "== The bounds, the tables and the example"
"$PY" -B checks/own_check.py

rejects() {                     # rejects NAME TEXT: exit code 1 and TEXT in the output, or we stop
  local out code=0
  out=$("$PY" -B checks/own_check.py --alter "$1" 2>&1) || code=$?
  if [ "$code" -ne 1 ] || ! grep -qF -- "$2" <<< "$out"; then
    printf '%s\n' "$out"; echo "ERROR: altered statement not rejected as expected: $1 (exit code $code)" >&2; exit 1
  fi
  echo "rejected: $1 ($(grep -F VIOLATED <<< "$out"))"
}
echo "== Altered statements, which must be rejected"
rejects lower "VIOLATED: lower constant < share"      # lower constant times 1.000001
rejects upper "VIOLATED: share < upper constant"      # upper constant times 0.999999
rejects bounded "VIOLATED: r(m) < share"              # lower end of bounded-rates.md times 1.000001
rejects table "VIOLATED: README table"                # one table entry changed in the last digit

if "$PY" -c 'import mpmath' 2> /dev/null; then
  echo "== The same bounds with certified intervals"
  "$PY" -B checks/interval_check.py
  echo "== The referee's program"
  "$PY" -B audit-opus/code/ref.py
else
  echo "SKIPPED: interval_check.py and ref.py need the Python package mpmath"
fi

echo "== Lean"
code=0
bash lean/run.sh || code=$?
if [ "$code" -eq 77 ]; then
  echo "ALL OTHER CHECKS PASSED. Lean was not run."
  exit 77
fi
[ "$code" -eq 0 ] || { echo "ERROR: the Lean check failed." >&2; exit 1; }
echo "ALL CHECKS PASSED"
