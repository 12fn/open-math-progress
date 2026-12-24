#!/usr/bin/env bash
# Runs the checks of this page, one at a time, on one core. No network. Nothing is written outside a temporary folder.
#   bash verify.sh        the short run, below 3 GB
#   bash verify.sh full   the same, then the longer random tests, and the certificates for three rounds are computed again
# PYTHON and CXX choose the interpreter and the compiler. Python needs numpy and scipy (for the certificates).
# Exit 0: everything passed. 1: a check failed. 64: unknown argument. 77: Python 3.10+, numpy, scipy or g++ is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 LC_ALL=C.UTF-8
MODE=${1:-default}
if [ $# -gt 1 ] || { [ $# -eq 1 ] && [ "$1" != full ]; }; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
PY=${PYTHON:-python3}; CXX=${CXX:-g++}
command -v "$PY" >/dev/null || { echo "missing: $PY" >&2; exit 77; }
command -v "$CXX" >/dev/null || { echo "missing: $CXX" >&2; exit 77; }
"$PY" -c 'import sys; sys.exit(sys.version_info<(3,10))' || { echo "missing: Python 3.10 or newer" >&2; exit 77; }
"$PY" -c 'import numpy, scipy' 2>/dev/null || { echo "missing: numpy and scipy for $PY" >&2; exit 77; }
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "CHECK FAILED near line $LINENO" >&2' ERR
fail(){ echo "CHECK FAILED: $*" >&2; exit 1; }
step(){ echo; echo "== $*"; }
build(){ "$CXX" -O2 -std=c++17 -o "$T/$2" "$1"; }
D=0
# run COMMAND...: shows the output; the command must succeed, and its last line must be "pass"
run(){
  echo "-- $(basename "$1") ${*:2}"
  "$@" > "$T/run.txt" 2>&1 || { cat "$T/run.txt"; fail "$*"; }
  cat "$T/run.txt"
  [ "$(tail -n 1 "$T/run.txt")" = pass ] || fail "no final 'pass': $*"
  D=$((D+1))
}

step "The worked example, the picture, and the search for a smallest failure"
run "$PY" checks/example.py
"$PY" checks/picture.py "$T/example.svg"
cmp "$T/example.svg" figures/example.svg || fail "the picture is not the one the program draws"
echo "the picture is the one the program draws"
run "$PY" checks/three_arm_examples.py

step "Theorem A: three arms"
run "$PY" checks/check_rule.py 1 1500
build checks/check_small.cpp small
run "$T/small"
run "$PY" checks/check_claims.py 1 1500 3
run "$PY" checks/check_from_start.py

step "Theorems C, D, E: several plays per round"
run "$PY" checks/batch_examples.py
build checks/rounds_tree.cpp rounds_tree
run "$T/rounds_tree"
run "$PY" checks/check_two_rounds.py 1 800
run "$PY" checks/check_three_rounds.py
run "$PY" checks/three_rounds_link.py
run "$PY" checks/unequal_examples.py

step "Theorem F: win/lose arms in random order"
run "$PY" checks/check_n_1.py
run "$PY" checks/many_laws.py

step "Theorem G: optional stopping"
run "$PY" checks/stop_examples.py
build checks/stop_claims.cpp stop_claims
run "$T/stop_claims"
[ "$D" = 16 ] || fail "$D programs instead of 16"

step "Altered statements, certificates and programs must be rejected"
N=0
# rejected WHAT: counts one rejection
rejected(){ N=$((N+1)); echo "rejected: $1"; }
# must_fail MESSAGE WHAT COMMAND...: the command must fail, and its last line must be an AssertionError with MESSAGE
must_fail(){
  local msg=$1 what=$2; shift 2
  if "$@" > "$T/altered.out" 2>&1; then fail "NOT rejected: $what"; fi
  tail -n 1 "$T/altered.out" | grep '^AssertionError' | grep -qF -- "$msg" || { cat "$T/altered.out"; fail "rejected for another reason: $what"; }
  rejected "$what"; echo "          $(tail -n 1 "$T/altered.out" | cut -c1-150)"
}
# alter FILE SED: a copy of checks/ in which FILE is altered
alter(){
  rm -rf -- "$T/altered"; cp -r checks "$T/altered"
  sed -e "$2" "checks/$1" > "$T/altered/$1"
  if cmp -s "checks/$1" "$T/altered/$1"; then fail "alteration had no effect: $1 $2"; fi
}
A="$T/altered"
alter example.py 's|F(11, 14), F(12, 14)|F(12, 14), F(12, 14)|'
must_fail "the rule wins with chance 11/14" "11/14 printed as 12/14 in the worked example" "$PY" "$A/example.py"
alter example.py 's|return a\[0\] == a\[1\] |return a[1] == a[2] |'
must_fail "a prior that fails the test passes it" "the test with the largest product in place of the smallest" "$PY" "$A/example.py"
alter check_rule.py 's/^def M(W): .*/def M(W): return True/'
must_fail "the rule is not best" "every prior on three arms is fine" "$PY" "$A/check_rule.py" 1 1500
alter batch_examples.py 's/^RULE_IS_BEST = False/RULE_IS_BEST = True/'
must_fail "rule 185671/186624 against 1114033/1119744" "the rule is best for four rounds of two" "$PY" "$A/batch_examples.py"
alter three_rounds_cert_1.json '0,/"cut":\[0,1,1,0,1\]/s//"cut":[0,1,1,1,1]/'
must_fail "order not decided at a leaf" "a changed entry in a certificate for three rounds" "$PY" "$A/check_three_rounds.py" "$A"
alter stop_examples.py 's/^CONVEX, CONCAVE = /CONCAVE, CONVEX = /'
must_fail "convex phi = max(u+2,0): best" "the stopping examples with the two utilities exchanged" "$PY" "$A/stop_examples.py"
alter check_n_1.py 's|assert (b, w) == (1, F(241, 243))|claim(b, w)|'
must_fail "rule 241/243 against 1" "the rule is best for two wins with four plays, arms in random order" "$PY" "$A/check_n_1.py"
# four errors planted by the referee that the programs did not notice at first
alter many_laws.py 's/return min(vals) if rule else max(vals)/return max(vals)/'
must_fail "AssertionError: ties" "second program of many_laws.py with luck in ties" "$PY" "$A/many_laws.py"
alter three_arm_examples.py 's/if K>>i&1) for i in range(3)\]; vals/if K>>i\&1 and K!=7 or K==4 and i==0) for i in range(3)]; vals/'
must_fail "not the example of the page" "wrong chances in three_arm_examples.py" "$PY" "$A/three_arm_examples.py"
alter check_from_start.py 's/t=sum(w)\*D\*\*left; return t,t/t=sum(w)*D**(left+(left>3)); return t,t/'
must_fail "the recorded (n,k,ratio) differ" "wrong total in check_from_start.py, part (b)" "$PY" "$A/check_from_start.py"
alter stop_claims.cpp 's/g\[x\]\*(kind==0?w+v\[x\]\*E(z)/g[x]*(kind==0?w+v[x]/'
build "$A/stop_claims.cpp" stop_altered
if "$T/stop_altered" > "$T/altered.out" 2>&1; then fail "NOT rejected: a dropped factor in stop_claims.cpp"; fi
case "$(tail -n 1 "$T/altered.out")" in ANCHOR*) ;; *) cat "$T/altered.out"; fail "rejected for another reason: a dropped factor in stop_claims.cpp";; esac
rejected "a dropped factor in stop_claims.cpp"
if "$PY" -O checks/example.py > "$T/altered.out" 2>&1; then fail "python -O was not refused"; fi
grep -qF "refuses to run under python -O" "$T/altered.out" || fail "python -O refused for another reason"
echo "python -O is refused"
[ "$N" = 11 ] || fail "$N rejections instead of 11"
echo "$N altered statements, certificates or programs rejected"

if [ "$MODE" = full ]; then
  step "Longer random tests"
  run "$PY" checks/check_claims.py 1 8000 3
  run "$PY" checks/many_laws.py full
  run "$T/stop_claims" full
  step "The certificates for three rounds, computed again"
  mkdir "$T/cert"
  run "$PY" checks/three_rounds.py 1 "$T/cert/three_rounds_cert_1.json"
  run "$PY" checks/three_rounds.py 2 "$T/cert/three_rounds_cert_2.json"
  run "$PY" checks/check_three_rounds.py "$T/cert"
  for i in 1 2; do
    if cmp -s "$T/cert/three_rounds_cert_$i.json" "checks/three_rounds_cert_$i.json"
    then echo "certificate $i: identical to the stored one"
    else echo "certificate $i: differs from the stored one, but it is valid too"; fi
  done
  [ "$D" = 22 ] || fail "$D programs instead of 22"
else
  echo
  echo "The longer tests were NOT run. For those: bash verify.sh full"
fi

echo
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
