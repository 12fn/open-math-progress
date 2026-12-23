#!/usr/bin/env bash
# Runs the checks of this page. No network. Nothing is written outside a temporary folder.
#   bash verify.sh        about one minute, below 3 GB, one core
#   bash verify.sh full   also the longer exhaustive runs and the long random tests of the second referee
# Exit 0: everything passed. 1: a check failed. 64: unknown argument. 77: Python 3.10+ or g++ is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 LC_ALL=C.UTF-8
MODE=${1:-default}
if [ $# -gt 1 ] || { [ "$MODE" != default ] && [ "$MODE" != full ]; }; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
PY=${PYTHON:-python3}; CXX=${CXX:-g++}
command -v "$PY" >/dev/null || { echo "missing: $PY" >&2; exit 77; }
command -v "$CXX" >/dev/null || { echo "missing: $CXX" >&2; exit 77; }
"$PY" -c 'import sys; sys.exit(sys.version_info<(3,10))' || { echo "missing: Python 3.10 or newer" >&2; exit 77; }
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "CHECK FAILED near line $LINENO" >&2' ERR
fail(){ echo "CHECK FAILED: $*" >&2; exit 1; }
step(){ echo; echo "== $*"; }
build(){ "$CXX" -O2 -std=c++17 -o "$T/$2" "$1"; }
# same NAME: the output "$T/NAME" must be the published one
same(){ cmp "$T/$1" "checks/expected/$1" || fail "output of $1 differs from checks/expected/$1"; }
# last FILE TEXT: the last line of FILE must contain TEXT
last(){ tail -n 1 "$1" | grep -qF -- "$2" || fail "no '$2' at the end of $1"; }

step "Statements, examples and small cases, straight from the definition"
"$PY" checks/check_statements.py > "$T/statements.txt"
same statements.txt
cat "$T/statements.txt"
"$PY" checks/check_definition.py > "$T/definition.txt"
last "$T/definition.txt" "identities ok on 20000 random schedules"
tail -n 1 "$T/definition.txt"

step "Steps of the proof: section 3, Proposition 11, sections 4 and 5"
"$PY" checks/check_main.py > "$T/main.txt"
last "$T/main.txt" "ok {"
tail -n 1 "$T/main.txt"
"$PY" checks/check_completion.py > "$T/completion.txt"
last "$T/completion.txt" "'completions': 3168"
cat "$T/completion.txt"
"$PY" checks/check_steps45.py > "$T/steps45.txt"
last "$T/steps45.txt" "ALL STEPS OF SECTIONS 4 AND 5 CONFIRMED"
tail -n 1 "$T/steps45.txt"

step "Exhaustive runs over all schedules, by call graphs"
for f in exhaust exhaust_gap check_gap exhaust_equality; do build checks/$f.cpp $f; done
{
  while read -r k m; do "$T/exhaust" "$k" "$m"; done <<< $'2 7\n2 8\n3 6\n3 7\n4 5\n4 6\n5 5\n5 6\n6 5\n7 4\n8 4'
  while read -r k m; do "$T/exhaust_gap" "$k" "$m"; done <<< $'2 5\n2 6\n2 7\n3 5\n3 6\n3 7\n4 5\n4 6\n5 5\n6 5'
  while read -r k m; do "$T/exhaust_equality" "$k" "$m"; done <<< $'2 2\n2 4\n2 6\n2 8\n3 2\n3 4\n3 6\n4 4\n4 6\n5 4\n6 4\n7 2'
  "$T/check_gap" 2 4 3 2 4 4 2 5 5 3 5 3 3 6 3 3 6 4 4 7 3 4 8 4
} > "$T/exhaustive.txt"
same exhaustive.txt
cat "$T/exhaustive.txt"

step "Programs of the two referees"
for f in bf bfeq bfle ref_bfs ref_search; do build audit/$f.cpp $f; done
{
  while read -r n k m; do "$T/bf" "$n" "$k" "$m" 200000; done <<< $'5 2 7\n6 2 9\n7 3 6\n8 3 7\n9 3 6\n9 4 5'
  while read -r n k m; do "$T/bfeq" "$n" "$k" "$m" 200000; done <<< $'5 2 6\n6 2 8\n7 3 4\n8 3 6\n9 3 6\n10 4 4'
  while read -r n k m; do "$T/bfle" "$n" "$k" "$m" 200000; done <<< $'5 2 7\n6 3 5\n7 3 5\n8 4 5'
} > "$T/referee1.txt" || fail "a program of the first referee"
if grep -qE "BAD|FALSE|COMPLETES|CAP" "$T/referee1.txt"; then fail "a program of the first referee"; fi
echo "first referee: $(grep -c ' ok$' "$T/referee1.txt") rows ok, $(grep -c 'bad 0$' "$T/referee1.txt") tests of Proposition 12 ok"
"$PY" audit/lem.py 5 60 > "$T/lem.txt"
echo "first referee, lemmas: $(tail -n 1 "$T/lem.txt" | cut -c1-150) ..."
while read -r n k; do "$T/ref_bfs" "$n" "$k" 3000000; done <<< $'5 2\n6 2\n7 3\n8 3\n8 4\n9 4' > "$T/referee2.txt"
if grep -qE "BAD|limit" "$T/referee2.txt"; then fail "ref_bfs of the second referee"; fi
echo "second referee: $(grep -c 'greedy-ok' "$T/referee2.txt") rows ok"
"$PY" audit/ref_complete.py > "$T/rc.txt"
last "$T/rc.txt" "incomplete 0"
"$PY" audit/ref_descent.py > "$T/rd.txt"
last "$T/rd.txt" "descents ok"
cat "$T/rc.txt" "$T/rd.txt"
"$T/ref_search" 5 > "$T/rs.txt" || fail "ref_search of the second referee"
echo "second referee, 5 s of local search: no violation"

step "Altered statements must be rejected"
N=0
# rejects MESSAGE FILE SED WHAT: a copy of the Python program FILE, altered by SED, must fail with MESSAGE
rejects(){
  sed -e "$3" "$2" > "$T/altered.py"
  if cmp -s "$2" "$T/altered.py"; then fail "alteration had no effect: $4"; fi
  if "$PY" "$T/altered.py" > "$T/altered.out" 2>&1; then fail "NOT rejected: $4"; fi
  tail -n 1 "$T/altered.out" | grep -F AssertionError | grep -qF -- "$1" || fail "rejected for another reason: $4"
  N=$((N+1)); echo "rejected: $4"
}
# rejects_cpp MESSAGE FILE SED WHAT ARGUMENTS...: the same for a C++ program
rejects_cpp(){
  local msg=$1 file=$2 ed=$3 what=$4; shift 4
  sed -e "$ed" "$file" > "$T/altered.cpp"
  if cmp -s "$file" "$T/altered.cpp"; then fail "alteration had no effect: $what"; fi
  build "$T/altered.cpp" altered
  if bash -c 'ulimit -c 0; "$@"; exit $?' _ "$T/altered" "$@" > "$T/altered.out" 2>&1; then fail "NOT rejected: $what"; fi
  grep -F -- "$msg" "$T/altered.out" | grep -qi "assert" || fail "rejected for another reason: $what"
  N=$((N+1)); echo "rejected: $what"
}
S=checks/check_statements.py
rejects "greedy is best" $S 's/if m<least(n,k):/if True:/' "greedy is best for every m"
rejects "closed form" $S 's/(i-1)\/\/q) for i/i\/\/q) for i/' "a closed form with floor(i/q) in place of floor((i-1)/q)"
rejects "gap at 2g-2" $S 's/<r\*r for s/<r*r+1 for s/' "at 2g-2 calls more than r^2 pairs are missing"
rejects "least number" $S 's/if g>=r+2 else/if g>=r+1 else/' "2g-2 calls suffice already for g = r+1"
rejects "(2) on the k x k grid" checks/check_main.py 's/d\*(b-q-2)/d*(b-q-1)/' "formula (2) with b-q-1 in place of b-q-2"
rejects "completion: somebody misses something" checks/check_completion.py 's/REPAIR=True/REPAIR=False/' "the completion without its repair step"
rejects_cpp "best>=Dg" checks/exhaust_gap.cpp 's/r\*r+2\*r\*q/r*r+2*r*q+1/' "at 2g-3 calls the bound r^2+2rq+1" 3 5
rejects_cpp "WANT" checks/exhaust_equality.cpp 's/#define WANT r/#define WANT (r+1)/' "at 2g-2 calls r+1 people miss something" 3 4
echo "$N altered statements rejected"

if [ "$MODE" = full ]; then
  step "Longer exhaustive runs"
  "$T/exhaust" 2 9
  "$T/exhaust" 4 7
  "$T/exhaust" 3 8
  "$T/exhaust_equality" 3 8
  step "Longer runs of the referees' programs"
  "$PY" audit/lem.py 11 400 > "$T/lem2.txt"
  echo "first referee, lemmas: 400 rounds ok"
  "$PY" audit/ref_lemmas.py 3 > "$T/rl.txt"
  last "$T/rl.txt" "no failure"
  cut -c1-150 "$T/rl.txt"
  "$T/ref_search" 60 > "$T/rs2.txt" || fail "ref_search of the second referee"
  cat "$T/rs2.txt"
fi

echo
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
