#!/usr/bin/env bash
# Runs the checks of this page. No network. Nothing is written outside a temporary folder. One job at a time, at most 4 cores.
#   bash verify.sh        two to five minutes, below 3 GB
#   bash verify.sh full   also longer random runs, about ten minutes at most
# Needs Python 3.10 or newer with numpy, sympy and mpmath; PYTHON names the interpreter.
# Exit 0: everything passed. 1: a check failed. 64: unknown argument. 77: a tool is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4
MODE=${1:-default}
if [ $# -gt 1 ] || { [ "$MODE" != default ] && [ "$MODE" != full ]; }; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
PY=${PYTHON:-python3}
command -v "$PY" >/dev/null || { echo "missing: $PY" >&2; exit 77; }
"$PY" -c 'import sys; sys.exit(sys.version_info<(3,10))' || { echo "missing: Python 3.10 or newer" >&2; exit 77; }
for m in numpy sympy mpmath; do
  "$PY" -c "import $m" 2>/dev/null || { echo "missing: the Python package $m (set PYTHON to an interpreter that has it)" >&2; exit 77; }
done
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "CHECK FAILED near line $LINENO" >&2' ERR
fail(){ echo "CHECK FAILED: $*" >&2; exit 1; }
step(){ echo; echo "== $*"; }

# Every program asserts its numbers and its counts, refuses to run without assertions, and stops with an error if one is wrong.
step "Numbers of the README and the picture"
"$PY" checks/check_example.py
"$PY" picture.py --check picture.svg
step "Same pace: Theorem B, the examples that reach the bound, conditions for no fall"
"$PY" checks/check_common.py
"$PY" checks/check_def.py
"$PY" checks/check_thresholds_def.py
step "Different paces: Theorem C, examples with 4 and 8 turns, search"
"$PY" checks/check_slopes_def.py
"$PY" checks/check_slopes.py
step "Programs of the referee"
R=0
for f in lemma1 ratio_rule common thresholds frailty slopes_identities slopes_numeric intervals; do
  "$PY" "checks/referee_$f.py" > "$T/referee.out" 2>&1 || { tail -n 5 "$T/referee.out" >&2; fail "referee_$f.py"; }
  tail -n 1 "$T/referee.out" | grep -qx "referee_$f: PASSED" || fail "referee_$f.py ended without its last line"
  R=$((R+1)); echo "referee_$f: PASSED"
done
[ "$R" -eq 8 ] || fail "not all programs of the referee ran"

step "Altered statements must be rejected"
N=0
# rejects MESSAGE FILE SED WHAT [ARGS]: a copy of FILE, altered by SED, must stop with the assertion MESSAGE
mkdir "$T/checks"; cp README.md "$T/README.md"
rejects(){
  sed -e "$3" "checks/$2" > "$T/checks/altered.py"
  if cmp -s "checks/$2" "$T/checks/altered.py"; then fail "alteration had no effect: $4"; fi
  # shellcheck disable=SC2086
  if "$PY" "$T/checks/altered.py" ${5:-} > "$T/altered.out" 2>&1; then fail "NOT rejected: $4"; fi
  tail -n 1 "$T/altered.out" | grep -F AssertionError | grep -qF -- "$1" || fail "rejected for another reason: $4"
  N=$((N+1)); echo "rejected: $4"
}
# the three errors that the referee planted and that an earlier version of these programs did not notice
rejects "slope formula against the definition" check_slopes.py 's/g = (w\*b\*h)\.sum(1)/g = (w*h).sum(1)/' "planted: pace b left out of the formula for the slope" "1 40 40"
rejects "4.2 bound on the rate" check_thresholds_def.py 's/assert a > 4\*rho/assert a > 4.2*rho/' "planted: 4.2 in place of 4 in the least rate at which a fall can start"
rejects "Phi does not give the slope of the rate" check_thresholds_def.py 's/m\*y\*(1+exp(l))/y*(1+exp(l))/' "planted: pace b_2 left out of the function Phi"
# more
rejects "4.1 closed form" check_def.py 's|crit = exp(2\*(rho+1)/(rho-1))/rho;|crit = exp(2*(rho+1)/(rho-1));|' "the exact condition for shares alone, without the ratio of the rates"
rejects "Theorem B" check_def.py 's/assert c <= 2\*(n-1), "Theorem B"/assert c <= 2*(n-2), "Theorem B"/' "at most n-2 falls for n groups with the same pace"
rejects "largest number of turns found" check_slopes.py 's/max(hist) == 4\*(n-1)/max(hist) == 2*(n-1)/' "at most one fall for two groups with different paces" "1 1000 40"
rejects "conversion of the shares" check_example.py 's/p = \[D(s)\*exp(x) for/p = [D(s) for/' "shares at the start used as shares at z = 0"
rejects "printed decimals" check_slopes_def.py "s/'4.5139'/'4.5140'/" "a wrong decimal in the example of Section 5.5"
[ "$N" -eq 8 ] || fail "not all alterations were tried"
echo "$N altered statements rejected"

if [ "$MODE" = full ]; then
  step "Longer random runs, other seeds"
  "$PY" checks/check_common.py 2 4000
  "$PY" checks/check_slopes.py 2 20000 60000
  "$PY" checks/check_slopes.py 3 20000 60000
fi

echo
[ "$MODE" = full ] || echo "Not run in this mode: the longer random runs."
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
