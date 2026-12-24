#!/usr/bin/env bash
# Runs the checks of this page. No network. Nothing is written outside a temporary folder.
#   bash verify.sh                            about two minutes, below 3 GB, one core; Lean is not run
#   FC=/path/to/project bash verify.sh full   also longer random tests and the Lean check (below 6 GB)
# FC is a Lean 4.33.1 project with a built Mathlib v4.33.1.
# Exit 0: everything passed. 1: a check failed. 64: unknown argument. 77: Python 3.10+, g++ or (full) Lean is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 LC_ALL=C.UTF-8
MODE=${1:-default}
if [ $# -gt 1 ] || { [ "$MODE" != default ] && [ "$MODE" != full ]; }; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
PY=${PYTHON:-python3}; CXX=${CXX:-g++}
command -v "$PY" >/dev/null || { echo "missing: $PY" >&2; exit 77; }
command -v "$CXX" >/dev/null || { echo "missing: $CXX" >&2; exit 77; }
"$PY" -c 'import sys; sys.exit(sys.version_info<(3,10))' || { echo "missing: Python 3.10 or newer" >&2; exit 77; }
if [ "$MODE" = full ]; then
  if [ -z "${FC:-}" ] || [ ! -f "$FC/lean-toolchain" ]; then echo "missing: for the full run set FC to a Lean 4.33.1 project with a built Mathlib" >&2; exit 77; fi
  PATH="$HOME/.elan/bin:$PATH" command -v lake >/dev/null || { echo "missing: lake" >&2; exit 77; }
fi
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "CHECK FAILED near line $LINENO" >&2' ERR
fail(){ echo "CHECK FAILED: $*" >&2; exit 1; }
step(){ echo; echo "== $*"; }
build(){ "$CXX" -O2 -std=c++17 -o "$T/$2" "$1"; }
# last FILE TEXT: the last line of FILE must be TEXT or begin with it
last(){ case "$(tail -n 1 "$1")" in "$2"*) ;; *) fail "'$2' is not the last line of $1";; esac; }

step "The examples of the page: all strategies, exact fractions"
"$PY" checks/examples.py > "$T/examples.txt"
last "$T/examples.txt" "examples ok"
cat "$T/examples.txt"
"$PY" checks/picture.py "$T/example.svg"
cmp "$T/example.svg" figures/example.svg || fail "the picture is not the one the program draws"
echo "the picture is the one the program draws"
build checks/check_tree.cpp tree
"$PY" checks/examples.py tree "$T/examples.cases"
"$T/tree" gaps < "$T/examples.cases" > "$T/tree0.txt"
cat "$T/tree0.txt"
last "$T/tree0.txt" "second program agrees on 7 cases (0 with a bad special arm, 1 with stopping); the rule is not best in 4"

step "The rule against the best strategy: 4,898 cases, exact integers"
"$PY" checks/check_families.py "$T/families.cases"
"$T/tree" < "$T/families.cases" > "$T/tree1.txt"
cat "$T/tree1.txt"
last "$T/tree1.txt" "second program agrees on 2386 cases (1181 with a bad special arm, 0 with stopping); the rule is not best in 0"
"$PY" checks/check_several.py "$T/several.cases"
"$T/tree" < "$T/several.cases" > "$T/tree2.txt"
cat "$T/tree2.txt"
last "$T/tree2.txt" "second program agrees on 2500 cases (1184 with a bad special arm, 0 with stopping); the rule is not best in 0"

step "The steps of the proof, and the addition on priors"
"$PY" checks/check_steps.py
"$PY" checks/priors.py

step "Programs of the referee"
build audit/own_tree.cpp own_tree
"$T/own_tree" > "$T/own_tree.txt" || { cat "$T/own_tree.txt"; fail "own_tree"; }
grep cases "$T/own_tree.txt"
last "$T/own_tree.txt" "counts as expected"
echo "(the last row is outside the theorem: there the rule fails in 78 cases, as it should)"
build audit/own_regret.cpp own_regret
"$T/own_regret" 1000 > "$T/own_regret.txt" || { cat "$T/own_regret.txt"; fail "own_regret"; }
tail -n 1 "$T/own_regret.txt"
"$PY" audit/ties.py
"$PY" audit/three_arms_any_prior.py > "$T/three.txt"
cut -d' ' -f1-6 "$T/three.txt"

step "Altered statements must be rejected"
N=0
# must_fail MESSAGE WHAT COMMAND...: the command must fail, and its last line must be an AssertionError with MESSAGE
must_fail(){
  local msg=$1 what=$2; shift 2
  if "$@" > "$T/altered.out" 2>&1; then fail "NOT rejected: $what"; fi
  tail -n 1 "$T/altered.out" | grep '^AssertionError' | grep -qF -- "$msg" || { cat "$T/altered.out"; fail "rejected for another reason: $what"; }
  N=$((N+1)); echo "rejected: $what"
}
# alter FILE SED: a copy of checks/ in which FILE is altered
alter(){
  rm -rf -- "$T/altered"; cp -r checks "$T/altered"
  sed -e "$2" "checks/$1" > "$T/altered/$1"
  if cmp -s "checks/$1" "$T/altered/$1"; then fail "alteration had no effect: $1 $2"; fi
}
E=checks/examples.py
must_fail "80/81 against 1" "the rule is best for any prior on two bad arms" "$PY" $E claim pair-prior
must_fail "5/6 against 1" "the rule is best for any prior on three arms" "$PY" $E claim varying-number
must_fail "19/27 against 20/27" "the rule is best if the player may stop" "$PY" $E claim stopping
must_fail "7/16 against 5/8" "the rule is best for the goal \"exactly one win\", which violates (C)" "$PY" $E claim one-win-exactly
must_fail "11/32 against 9/16" "the second likeliest arm is best" "$PY" $E claim second-likeliest
alter dp.py 's/arms=\[i for i in arms if q\[i\]==max(q)\]/arms=[i for i in arms if q[i]==sorted(q)[-2]]/'
must_fail "the rule is not best" "the second likeliest arm is best, in the 2,398 cases" "$PY" "$T/altered/check_families.py" "$T/x"
alter check_families.py 's/if all(z>=0 for z in c): sg=1/if any(z>=0 for z in c): sg=1/'
must_fail "the rule is not best" "(C) at one fund only is enough" "$PY" "$T/altered/check_families.py" "$T/x"
alter check_steps.py 's/REQUIRE_T_BELOW_B=True/REQUIRE_T_BELOW_B=False/'
must_fail "Cross_n" "the cross-comparison without its last condition" "$PY" "$T/altered/check_steps.py"
alter check_steps.py 's/)==(b-a)\*E1/)==(b-a)*P.c[1]/'
must_fail "formula (3)" "formula (3) without the odds of the third arms" "$PY" "$T/altered/check_steps.py"
if "$T/own_tree" 2 > "$T/altered.out"; then fail "NOT rejected: the rule turned round, in the program of the referee"; fi
last "$T/altered.out" "UNEXPECTED COUNT"
N=$((N+1)); echo "rejected: the rule turned round, in the program of the referee"
sed -e '3s/[0-9]*$/1/' "$T/several.cases" > "$T/altered.cases"
if cmp -s "$T/several.cases" "$T/altered.cases"; then fail "alteration had no effect: case 3"; fi
if "$T/tree" < "$T/altered.cases" > "$T/altered.out"; then fail "NOT rejected: a wrong number in one case"; fi
last "$T/altered.out" "MISMATCH line 3"
N=$((N+1)); echo "rejected: a wrong number in one case, by the second program"
if "$T/tree" < "$T/examples.cases" > "$T/altered.out"; then fail "NOT rejected: the examples as cases of the theorem"; fi
last "$T/altered.out" "GAP"
N=$((N+1)); echo "rejected: the examples of failure as cases of the theorem, by the second program"
echo "$N altered statements rejected"

if [ "$MODE" = full ]; then
  step "Longer run of the referee's program on the three statements"
  "$T/own_regret" 4000 > "$T/own_regret2.txt" || { cat "$T/own_regret2.txt"; fail "own_regret"; }
  tail -n 1 "$T/own_regret2.txt"
  step "Lean"
  bash lean/check.sh altered
else
  echo
  echo "Lean was NOT run. For that: FC=/path/to/project bash verify.sh full"
fi

echo
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
