#!/usr/bin/env bash
# Runs the checks, see README.md.  Needs Python 3; python-flint, numpy and sympy are optional.  No network.  The Lean step is optional too: set FC to a project with a built Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=          # several checks rely on assert
PY="${PYTHON:-python3}"
skipped=""
have(){ "$PY" -c "import $1" 2> /dev/null; }
must_fail(){                    # must_fail TEXT command...: exit code 1 and TEXT in the output, or we stop
  local text="$1" out code=0; shift
  out=$("$@" 2>&1) || code=$?
  printf '%s\n' "$out"
  if [ "$code" -ne 1 ] || ! printf '%s\n' "$out" | grep -q -- "$text"; then
    echo "ERROR: an altered statement was not rejected as expected (exit code $code)." >&2
    exit 1
  fi
  echo "   rejected, as it should be"
}
must_say(){                     # must_say TEXT OUTPUT
  if ! printf '%s\n' "$2" | grep -qF -- "$1"; then echo "ERROR: expected output is missing: $1" >&2; exit 1; fi
}

echo "== Worked examples"
"$PY" -B checks/example.py
echo "== Altered example: one leak rate changed"
must_fail "DIFFERENT" "$PY" -B checks/example.py --altered

echo "== Lemma 3: condition (H) and vertex-disjoint paths"
"$PY" -B checks/check_linkages.py
echo "== Altered condition: without the +1"
must_fail "FAIL: the two conditions differ" "$PY" -B checks/check_linkages.py --altered

echo "== Theorem A by ranks"
"$PY" -B checks/own_rank_check.py --models 600 --seed 5
echo "== Altered statement: leaks everywhere except at the output"
must_fail "violations=[1-9]" "$PY" -B checks/own_rank_check.py --models 600 --seed 5 --leaks miss-output

echo "== Referee's rank program"
for args in "1 all 1" "2 all 1" "3 all 1" "4 1500 5" "5 600 8"; do
  out=$("$PY" -B audit-opus/code/ref_ranks.py $args)
  printf '%s\n' "$out"
  must_say "VIOLATIONS 0 []" "$out"
done

if have sympy; then
  echo "== Referee's exact checks"
  out=$("$PY" -B audit-opus/code/exact_checks.py)
  printf '%s\n' "$out"
  must_say "failures 0" "$out"
  must_say "Ex 3.21 first In 1 Out 2 full dim 7 {(1, 2): (7, True), (1, 3): (6, False), (1, 4): (6, False), (2, 3): (7, True), (2, 4): (7, True), (3, 4): (6, False)}" "$out"
  must_say "Ex 3.21 second In 1 Out 2 full dim 7 {(1, 2): (7, True), (1, 3): (6, False), (1, 4): (7, True), (2, 3): (7, True), (2, 4): (6, False), (3, 4): (7, True)}" "$out"
else
  skipped="$skipped exact_checks.py(sympy)"
fi

if have flint; then
  echo "== Theorem A in exact fractions"
  "$PY" -B checks/check_identity.py 1 3000
  echo "== Theorem C"
  for n in 2 3 4; do "$PY" -B checks/check_scaling.py "$n" 1; done
else
  skipped="$skipped check_identity.py(python-flint) check_scaling.py(python-flint)"
fi

if have flint && have numpy; then
  echo "== Theorems A and B by ranks"
  "$PY" -B checks/check_ranks.py 2 all 1 exact
  "$PY" -B checks/check_ranks.py 3 all 1 exact
  "$PY" -B checks/check_ranks.py 4 all 1 mod
  "$PY" -B checks/check_ranks.py 5 random 15000 5 mod
  "$PY" -B checks/check_ranks.py 6 random 8000 6 mod
  echo "== Two rank programs compared"
  "$PY" -B checks/cross_check.py
else
  skipped="$skipped check_ranks.py(python-flint,numpy) cross_check.py(python-flint,numpy)"
fi

FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
if ! command -v lake > /dev/null; then
  skipped="$skipped ExtraLeaks.lean(Lean)"
elif [ ! -e "$FC/lean-toolchain" ]; then
  skipped="$skipped ExtraLeaks.lean(Mathlib-project,see-FC)"
else
  echo "== Lean: part 2 of Theorem A"
  if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/ExtraLeaks.lean; then
    echo "ERROR: the Lean file uses a forbidden word." >&2; exit 1
  fi
  out=$(bash lean/run.sh 2>&1) || { printf '%s\n' "$out"; exit 1; }
  printf '%s\n' "$out"
  for t in ExtraLeaks.coeffPoly_eq_minor ExtraLeaks.theoremA_pointwise ExtraLeaks.theoremA ExtraLeaks.theoremA_minor ExtraLeaks.theoremA_general ExtraLeaks.theoremA_general_minor ExtraLeaks.theoremA_two_leak_sets ExtraLeaks.params_nonempty; do
    must_say "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"
  done
  if printf '%s\n' "$out" | grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]"; then
    echo "ERROR: unexpected Lean output." >&2; exit 1
  fi
fi

if [ -n "$skipped" ]; then
  echo "SKIPPED, not installed:$skipped"
  echo "ALL OTHER CHECKS PASSED"
else
  echo "ALL CHECKS PASSED"
fi
