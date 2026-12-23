#!/usr/bin/env bash
# bash verify.sh        short checks, about four minutes, one core, under 1 GB
# bash verify.sh full   the same with larger sizes, about ten minutes
# Needs Python 3 with numpy and mpmath, and g++. scipy is used for one check if it is there.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
PY="${PYTHON:-python3}"

if [ "$#" -gt 1 ]; then
  echo "usage: bash verify.sh [full]" >&2
  exit 64
fi
mode="${1-default}"
case "$mode" in
  default | full) ;;
  *) echo "usage: bash verify.sh [full]" >&2; exit 64 ;;
esac
if ! command -v g++ > /dev/null; then
  echo "g++ was not found; nothing was checked" >&2
  exit 1
fi
if ! "$PY" -c 'import numpy, mpmath'; then
  echo "Python needs numpy and mpmath; nothing was checked" >&2
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O2 -std=c++17 -o "$tmp/gauge_dp" checks/gauge_dp.cpp
export GAUGE_DP="$tmp/gauge_dp"

run() {
  echo "== $*"
  "$PY" -B "$@"
}

# An altered statement must be rejected with exit code 3 and a line "REJECTED".
must_reject() {
  echo "== $* (must be rejected)"
  local out code=0
  out=$("$PY" -B "$@" 2>&1) || code=$?
  echo "$out"
  if [ "$code" -ne 3 ] || ! grep -q '^REJECTED' <<< "$out"; then
    echo "FAILED: the altered statement was not rejected as expected (exit code $code)" >&2
    exit 1
  fi
}

run checks/statement.py
must_reject checks/statement.py swapped-rates
must_reject checks/statement.py shifted-limit
must_reject checks/statement.py offset-factor
must_reject checks/statement.py skipped-fare
if "$PY" -c 'import scipy' 2> /dev/null; then
  run checks/several_fares_check.py
else
  echo "SKIPPED: checks/several_fares_check.py, because scipy was not found"
fi

if [ "$mode" = default ]; then
  run checks/check_proof.py quick
  run checks/check_limits.py 100
  echo "SKIPPED: larger sizes, all entries of the table beyond n = 400, the referees' programs. See README.md"
  echo "NOT CHECKED BY MACHINE: the limit lemmas 3.1, 4.2, 5.1, 6.1, 6.2 (read by the referees)"
  echo "ALL SHORT CHECKS PASSED"
  exit 0
fi

run checks/check_proof.py
run checks/check_limits.py 400
run checks/long_check_B.py 400
run checks/several_fares.py
echo "SKIPPED: the table for n = 1600 and 6400, and the referees' programs. See README.md"
echo "NOT CHECKED BY MACHINE: the limit lemmas 3.1, 4.2, 5.1, 6.1, 6.2 (read by the referees)"
echo "ALL CHECKS PASSED"
