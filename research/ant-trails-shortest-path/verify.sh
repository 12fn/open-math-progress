#!/usr/bin/env bash
# Checks for this page. usage: bash verify.sh        (a few minutes, a selection)
#                              bash verify.sh full   (everything, 20 to 40 minutes)
# One job at a time, one core, no network. Needs python3 with numpy, networkx and mpmath, and a C++17 compiler (g++, or set CXX).
# Exit codes: 0 all checks passed, 1 a check failed, 2 wrong usage, 77 a tool is missing and nothing was checked.
set -euo pipefail
case "$#:${1:-}" in
  0:) MODE=quick ;;
  1:full) MODE=full ;;
  *) echo "usage: bash verify.sh [full]" >&2; exit 2 ;;
esac
cd "$(dirname "${BASH_SOURCE[0]}")/checks"
PY="${PYTHON:-python3}"; CC="${CXX:-g++}"; export CXX="$CC"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
command -v "$CC" >/dev/null 2>&1 || { echo "NOT CHECKED: no C++ compiler found (tried $CC). Set CXX."; exit 77; }
command -v "$PY" >/dev/null 2>&1 || { echo "NOT CHECKED: no Python found (tried $PY). Set PYTHON."; exit 77; }
for pkg in numpy networkx mpmath; do
  "$PY" -c "import $pkg" >/dev/null 2>&1 || { echo "NOT CHECKED: the Python package $pkg is missing."; exit 77; }
done
B="$(mktemp -d)"; trap 'rm -rf -- "$B"' EXIT
fail() { echo "FAILED: $1"; exit 1; }
STEPS=0
# step NAME INPUT_FILE COMMAND ...: the command must end with exit code 0 and with the line ALL OK
step() {
  local name="$1" input="$2" t0=$SECONDS; shift 2
  STEPS=$((STEPS+1))
  if ! "$@" <"$input" >"$B/log" 2>&1; then tail -n 15 "$B/log"; fail "$name"; fi
  [ "$(tail -n 1 "$B/log")" = "ALL OK" ] || { tail -n 15 "$B/log"; fail "$name (no final ALL OK)"; }
  echo "== $name ($((SECONDS-t0)) s)"
  sed '$d' "$B/log" | tail -n "${SHOW:-2}" | cut -c1-260
}
N=/dev/null
for p in hunt starts check_climb check_series check_periodic_run; do "$CC" -std=c++17 -O2 -o "$B/$p" "$p.cpp" || fail "compiling $p.cpp"; done

echo "--- additive growth: the counterexample (section I) and section J"
SHOW=4 step "interval certificate of the four starts" $N "$PY" cert_I.py
SHOW=4 step "second interval program: full model, no symmetry, must agree" $N "$PY" cert_full.py
SHOW=6 step "planted errors in the certificate must be noticed" $N "$PY" cert_full.py planted
step "model stepped with 60 digits, sections I and J" $N "$PY" check_I.py
step "every inequality of Theorems I1 and J" $N "$PY" check_I1.py 1
SHOW=9 step "a cycle that loses ants (Theorem L), with controls that must recover" $N "$PY" check_lossy.py
SHOW=11 step "growth by a factor per step (Theorem N), with controls that must recover" $N "$PY" check_mult.py
step "zero-loss cycle on the only path, exact fractions" $N "$PY" check_llc.py
SHOW=20 step "README example" $N "$B/starts" example
SHOW=9 step "numerical trap from scents between 1/30 and 30 (no proof)" $N "$B/starts" far

echo "--- the positive results"
step "steady states and their stability (A, B)" $N "$PY" check_AB.py 1 60
step "ties (H)" $N "$PY" tie_spectrum.py 1 2000
step "inequality of section C" $N "$PY" check_C.py 1 60
step "slow evaporation (V, D)" $N "$PY" check_D2.py 1 40 20
step "constant inflow, every delta (E)" $N "$PY" check_E.py 1 100
step "additive growth, every delta (F), and the speed" $N "$PY" check_F.py 1

echo "--- networks without directed cycles (P, R, T)"
SHOW=3 step "detours on a best path (Theorem P), 24 random networks" $N "$B/check_series" 24 1
step "ties (Theorem R), exact identity" $N "$PY" check_ties.py 150 1
step "periodic inflow (Theorem T), exact fractions" $N "$PY" check_periodic.py

echo "--- further failures (Q, L', N')"
SHOW=12 step "a long cycle (Theorem Q), with two controls that must recover" $N "$PY" check_long_cycle.py
SHOW=6 step "interval certificate: no ants inside at the start (Theorem L')" $N "$PY" cert_lossy_empty.py
SHOW=4 step "interval certificate: no ants inside at the start (Theorem N')" $N "$PY" cert_mult_empty.py

echo "--- altered statements and certificates must be rejected"
SHOW=30 step "altered.py" $N "$PY" altered.py

echo "--- numerical searches (evidence, not proof; a slow fall is not a trap)"
step "17 slowest networks of a hill climb all recover" $N "$B/check_climb" climb_ends.txt 100000000
for k in ones uniform; do for dl in .5 .9; do step "random starts of the paper's kind: $k, delta $dl" $N "$B/starts" random $k $dl 400 20000 1; done; done
step "random starts over 6 decades" $N "$B/starts" random wide .5 2000 1500 1
# hunt.cpp against an independent stepper
for a in "const 5 40 300 1 .98 8 .0001 .9" "add 5 40 300 1 .9 6 .001 .9" "mult 5 10 3000 1 .98 8 .001 .97"; do
  set -- $a
  DUMP=1 "$B/hunt" $a >"$B/dump" || fail "hunt $a"
  step "independent stepper agrees with hunt.cpp: $1" "$B/dump" "$PY" check_hunt.py "$1" "$3"
done
# hunts: small ones here, the complete ones with "full"
hunt() { # KIND RUNS then the arguments of hunt.cpp
  local kind="$1" runs="$2"; shift 2
  if [ "$kind" = dag ] || [ "$kind" = constdag ]; then DAG=1 "$B/hunt" "$@" >"$B/out" || fail "hunt $*"; else "$B/hunt" "$@" >"$B/out" || fail "hunt $*"; fi
  [ "$kind" != constdag ] || kind=const
  step "hunt $*" "$B/out" "$PY" check_logs.py "$kind" "$runs"
}
if [ "$MODE" = quick ]; then
  hunt const 4000 const 11 4000 2000 4 .98 8 .0001 .5
  hunt mult 1500 mult 21 1500 3000 4 .98 8 .001 .97
  hunt add 1000 add 31 1000 1000 2 .9 6 .001 .7
  hunt dag 1000 add 41 1000 1000 2 .9 6 .001 .9
else
  hunt const 300000 const 11 300000 2000 4 .98 8 .0001 .5
  hunt const 60000 const 12 60000 3000 4 .97 40 .0001 .3
  hunt const 60000 const 13 60000 3000 4 .995 12 .3 .97
  hunt constdag 200000 const 51 200000 2000 4 .98 8 .0001 .9
  hunt mult 60000 mult 21 60000 3000 4 .98 8 .001 .97
  hunt add 1500 add 31 1500 1000 3 .9 6 .001 .7
  hunt dag 4000 add 41 4000 1000 3 .9 6 .001 .9
  bash followup.sh "$B/hunt" cyclic >"$B/out" || fail "followup cyclic"
  step "13 falling runs on networks with cycles, followed to 3e7 steps" "$B/out" "$PY" check_logs.py cyclic
  bash followup.sh "$B/hunt" acyclic >"$B/out" || fail "followup acyclic"
  step "8 falling runs on acyclic networks, followed to 3e7 steps" "$B/out" "$PY" check_logs.py acyclic
  for k in ones uniform decade; do for dl in .1 .5 .9; do step "random starts: $k, delta $dl" $N "$B/starts" random $k $dl 400 20000 1; done; done
  for dl in .1 .3 .7 .9; do step "random starts over 6 decades, delta $dl" $N "$B/starts" random wide $dl 2000 1500 1; done
  step "ties, 20000 states" $N "$PY" tie_spectrum.py 1 20000
  step "steady states, 300 more" $N "$PY" check_AB.py 2 300
  step "section C, more" $N "$PY" check_C.py 2 1000
  step "section D, more" $N "$PY" check_D2.py 2 300 20
  step "section E, more" $N "$PY" check_E.py 2 2000
  step "section E, long runs, all must finish" $N "$PY" check_E.py 3 100 long
  for s in 2 3 4; do step "section F, seed $s" $N "$PY" check_F.py $s; step "section I and J, seed $s" $N "$PY" check_I1.py $s; done
  SHOW=3 step "Theorem P, 160 random networks" $N "$B/check_series" 160 1
  step "Corollary P1, the smallest network left open near ties" $N "$PY" check_smallest.py
  step "Theorem R, more" $N "$PY" check_ties.py 400 2
  SHOW=10 step "Theorem T, the model stepped" $N "$B/check_periodic_run"
  SHOW=4 step "Theorem L', two starts followed for a long time (60 digits, no certificate), with controls" $N "$PY" check_empty_long.py
fi
echo "--- the shipped logs of the complete searches say what the page says"
step "constant inflow" logs/constant.txt "$PY" check_logs.py const 620000
step "multiplicative growth" logs/multiplicative.txt "$PY" check_logs.py mult 60000
step "additive growth, with cycles" logs/additive.txt "$PY" check_logs.py add 1500
step "additive growth, acyclic" logs/additive_acyclic.txt "$PY" check_logs.py dag 4000
step "follow-up, with cycles" logs/additive_followup.txt "$PY" check_logs.py cyclic
step "follow-up, acyclic" logs/additive_acyclic_followup.txt "$PY" check_logs.py acyclic
[ "$MODE" = full ] || echo "NOT RUN in this selection: the complete random searches (their logs are in checks/logs) and more random seeds, and long runs for P, P1, T and L'. Use: bash verify.sh full"
echo "ALL $STEPS CHECKS PASSED ($MODE)"
