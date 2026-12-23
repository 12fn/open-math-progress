#!/usr/bin/env bash
# Quick exact checks, wrong inputs that must be rejected, and the Lean file for Theorem A. About five minutes.
# "bash verify.sh full" also runs the long parts (up to about 40 minutes more).
# PYTHON chooses the interpreter, FC the folder of a Lean project with a built Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
FULL=${1:-}
export PYTHONDONTWRITEBYTECODE=1
export PATH="$PATH:$HOME/.elan/bin"

if ! "$PY" -c 'import sympy, numpy' 2> /dev/null; then
  echo "Python with sympy and numpy is needed. Set PYTHON to such an interpreter."
  exit 1
fi

# A program that must accept: it has to end with exit code 0 and print the given line.
accept() {
  local want=$1 out
  shift
  echo "--- $*"
  if ! out=$("$PY" "$@" 2>&1); then
    printf '%s\n' "$out" | tail -n 5
    echo "FAILED: $*"
    exit 1
  fi
  printf '%s\n' "$out" | tail -n 3 | cut -c1-200
  if ! grep -qF -- "$want" <<< "$out"; then
    echo "FAILED: $* did not print: $want"
    exit 1
  fi
}

# A wrong input: the program has to refuse it for the right reason, which is the given text.
reject() {
  local want=$1 out
  shift
  echo "--- wrong input: $*"
  if out=$("$PY" "$@" 2>&1); then
    echo "FAILED: the wrong input was accepted: $*"
    exit 1
  fi
  if ! grep -qE -- "$want" <<< "$out"; then
    printf '%s\n' "$out" | tail -n 5
    echo "FAILED: $* stopped for another reason"
    exit 1
  fi
  echo "rejected, as it should be"
}

echo "Theorem A"
accept "ALL IDENTITIES EXACT, 6 wrong inputs rejected" checks/check_theorem_a.py
echo "Theorem B, identities"
accept "altered certificate rejected" checks/check_identity.py
accept "link identity exact" checks/check_link.py
accept "altered Theta formula rejected" checks/check_equations.py
echo "Theorem B, inequalities"
accept "ALL PROVED" checks/check_B.py
accept "SECOND READING PASSED" checks/second_reading.py
reject "^AssertionError: .'case I " checks/check_B.py V
reject "^NOT PROVED" checks/check_Bplus.py big
reject "^NOT PROVED" checks/check_Bplus.py mu

if [ "$FULL" = full ]; then
  accept "ALL PROVED" checks/check_Bplus.py
  accept "SECOND READING PASSED" checks/second_reading.py all
  accept "cell 16 with 20 <= beta <= 400 -> rejected" checks/second_reading.py bad
else
  echo "SKIPPED (long): checks/check_Bplus.py, which covers cells 5 to 16 and the covering of the ranges, 4 to 10 minutes."
  echo "SKIPPED (long): checks/second_reading.py for the other cells ('all') and its wrong inputs ('bad')."
  echo "So cells 5 to 13 were NOT checked in this run."
fi

echo "Lean"
LEANOUT=0
if [ "$FULL" = full ]; then
  bash lean/run.sh || LEANOUT=1
else
  bash lean/run.sh A || LEANOUT=1
  echo "SKIPPED (long): the Lean files for Theorem B. Run: bash lean/run.sh"
fi
if [ "$LEANOUT" -ne 0 ]; then
  echo "FAILED: Lean"
  exit 1
fi
echo "VERIFY FINISHED: every check that was run has passed. Parts marked SKIPPED above were not run."
