#!/usr/bin/env bash
# Runs the checks, see README.md.   usage: bash verify.sh
# Needs Python 3 and its standard library.  No network.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=          # the checks rely on assert
PY="${PYTHON:-python3}"
if [ "$#" -gt 0 ]; then
  echo "unknown argument.  usage: bash verify.sh" >&2
  exit 64
fi

must_fail(){                    # must_fail TEXT command...: exit code 1 and TEXT in the output, or we stop
  local text="$1" out code=0; shift
  out=$("$@" 2>&1) || code=$?
  printf '%s\n' "$out" | tail -n 1
  if [ "$code" -ne 1 ] || ! printf '%s\n' "$out" | grep -qF -- "$text"; then
    printf '%s\n' "$out" >&2
    echo "ERROR: an altered statement was not rejected as expected (exit code $code)." >&2
    exit 1
  fi
  echo "   rejected, as it should be"
}

echo "== Three-user example and constants"
"$PY" -B checks/example.py
echo "== Lemma 0, exact"
"$PY" -B checks/lemma0.py
echo "== Altered Lemma 0: separating jobs of weight 1"
must_fail "FAIL: least weighted tardiness" "$PY" -B checks/lemma0.py --altered
echo "== Lemma 1, 50 digits"
"$PY" -B checks/lemma1.py
echo "== Altered Lemma 1: the order is not reversed"
must_fail "FAIL: Lemma 1 without the reversal" "$PY" -B checks/lemma1.py --altered
echo "== Part (ii), the program as printed, exact"
"$PY" -B checks/cycles.py
echo "ALL CHECKS PASSED"
