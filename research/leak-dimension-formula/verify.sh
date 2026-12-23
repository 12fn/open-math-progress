#!/usr/bin/env bash
# Runs the checks, see README.md.   usage: bash verify.sh [full]
# Needs Python 3 and its standard library.  sympy is optional: without it the symbolic checks are skipped with a message.  No network.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=          # the checks rely on assert
PY="${PYTHON:-python3}"
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != full ]; }; then
  echo "unknown argument.  usage: bash verify.sh [full]" >&2
  exit 64
fi
full="${1:-}"
skipped=""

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

echo "== Worked example, exact"
"$PY" -B checks/example.py
echo "== Altered formula: the paths may share a compartment"
must_fail "FAIL: the formula is wrong for the leak sets" "$PY" -B checks/example.py --altered

echo "== Outputs that no input reaches, exact"
"$PY" -B checks/convention.py
echo "== Altered statement: Theorem 1 for the paper's map, without the convention"
must_fail "FAIL: Theorem 1 is false for the paper's map without the convention" "$PY" -B checks/convention.py --altered

echo "== All theorems, modulo a prime"
"$PY" -B checks/check_theorems.py 2 all 1
"$PY" -B checks/check_theorems.py 3 all 1
"$PY" -B checks/check_theorems.py 4 300 2
"$PY" -B checks/check_theorems.py sinks 100 5
for name in sinks ones equality; do
  echo "== Altered statement: $name"
  must_fail "FAIL: altered" "$PY" -B checks/check_theorems.py 3 all 1 --altered "$name"
done

echo "== Theorem 1 in 35,122 cases with four compartments, modulo a prime"
"$PY" -B checks/count_exceptions.py
echo "== Directed cycles, exact and modulo a prime"
"$PY" -B checks/check_cycles.py
echo "== Two steps in the proof of Theorem 4, modulo a prime"
"$PY" -B checks/check_steps.py

echo "== Referee's programs, rational arithmetic at random points"
"$PY" -B checks/run_referee.py cross
if [ -z "$full" ]; then
  "$PY" -B checks/run_referee.py exact
else
  "$PY" -B checks/run_referee.py exact-full
  "$PY" -B checks/run_referee.py maximal
  echo "== More random models, modulo a prime"
  "$PY" -B checks/check_theorems.py 4 2000 11
  "$PY" -B checks/check_theorems.py 5 400 12
  "$PY" -B checks/check_theorems.py sinks 1000 13
fi

if "$PY" -c "import sympy" 2> /dev/null; then
  echo "== Referee's counterexamples, symbolic"
  "$PY" -B checks/run_referee.py symbolic
else
  skipped="$skipped symbolic-counterexamples(sympy)"
fi

if [ -z "$full" ]; then echo "Only with 'bash verify.sh full': 5,778 more exact cases, the eight large maximal models, more random models"; fi
if [ -n "$skipped" ]; then
  echo "SKIPPED, not installed:$skipped"
  echo "ALL OTHER CHECKS PASSED"
else
  echo "ALL CHECKS PASSED"
fi
