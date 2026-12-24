#!/usr/bin/env bash
# Checks for this page.  No network.  One job at a time.
#   bash verify.sh        certificates, small random batches, the simulation, and altered statements that must be rejected
#   bash verify.sh full   the same, then the larger batches and the tables quoted in the text
# Needs g++ and Python 3 with numpy, scipy and mpmath (another Python: PYTHON=...).
# Exit codes: 0 all passed, 1 a check failed, 64 unknown argument, 77 a needed tool is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 LC_ALL=C
PY=${PYTHON:-python3}

if [ $# -gt 1 ]; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
case "${1-}" in
  "") MODE=main ;;
  full) MODE=full ;;
  *) echo "unknown argument: $1 (usage: bash verify.sh [full])" >&2; exit 64 ;;
esac
if ! command -v g++ >/dev/null 2>&1; then echo "NOT RUN: g++ is missing. Install g++ and try again." >&2; exit 77; fi
if ! command -v "$PY" >/dev/null 2>&1; then echo "NOT RUN: Python 3 is missing ($PY). Set PYTHON to a Python 3." >&2; exit 77; fi
if ! "$PY" -c 'import numpy,scipy,mpmath' >/dev/null 2>&1; then echo "NOT RUN: numpy, scipy or mpmath is missing in $PY." >&2; exit 77; fi

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
trap 'echo "FAILED (line $LINENO)" >&2' ERR
OUT=$T/out

step() { echo; echo "[$SECONDS s] $*"; }
fail() { echo "FAILED: $*" >&2; exit 1; }
cxx()  { g++ -O2 "$1" -o "$2"; }
# ok CMD...: must end with exit code 0.  The last line of its output is shown.
ok() { local rc=0; "$@" >"$OUT" 2>&1 || rc=$?
  if [ $rc -ne 0 ]; then tail -5 "$OUT" >&2; fail "exit code $rc from: $(basename "$1") ${*:2}"; fi
  tail -1 "$OUT" | cut -c1-260; }
# has TEXT: the last output must contain TEXT
has() { grep -qF -- "$1" "$OUT" || { tail -5 "$OUT" >&2; fail "expected in the output: $1"; }; }
# altered FILE OLD NEW: a copy of checks/ in which OLD is replaced by NEW in FILE (OLD must occur exactly once)
altered() { rm -rf "$T/alt"; cp -r checks "$T/alt"
  "$PY" - "$T/alt/$1" "$2" "$3" <<'P'
import sys
f,a,b=sys.argv[1:]; s=open(f).read()
if s.count(a)!=1: sys.exit("altered(): the text to change occurs %d times"%s.count(a))
open(f,"w").write(s.replace(a,b))
P
}
# rejects PATTERN CMD...: must end with a nonzero exit code AND say why
rejects() { local pat=$1 rc=0; shift; "$@" >"$OUT" 2>&1 || rc=$?
  [ $rc -ne 0 ] || fail "altered statement was accepted: $(basename "$1") ${*:2}"
  grep -qE -- "$pat" "$OUT" || { tail -5 "$OUT" >&2; fail "stopped for another reason: $(basename "$1") ${*:2}"; }
  echo "rejected, as it must be: $(grep -E -- "$pat" "$OUT" | head -1 | cut -c1-200)"; }

step "compiling"
for f in cert condcheck simulate libm_margin check_dz; do cxx checks/$f.cpp "$T/$f"; done

step "the library's exp and log are far better than the 1e-12 that cert.cpp allows (random points)"
ok "$T/libm_margin" 1000000

step "C1: an example that needs three switches (interval arithmetic, all food levels)"
ok "$T/cert" 1 5 .6 0 100 .05 200
has "Y at optimum in [0.583719486,0.583719718] pattern 0101"; has "RESULT CERTIFIED"
step "C2: plaice, Theorem 3 at every food level (intervals, second program)"
ok "$PY" checks/iv_checks.py 2
step "C3: maturity size .2, .48 (cert.cpp) and .38 (iv_checks.py)"
ok "$T/cert" .2 .3 .2 0 156 .003 200
has "pattern 01"; has "RESULT CERTIFIED"
ok "$T/cert" .2 .3 .48 0 156 .003 200
has "pattern 01"; has "RESULT CERTIFIED"
ok "$PY" checks/iv_checks.py 1
step "C4: two separate local maxima over the food level"
ok "$T/cert" 8.7861 23.077 .54465 .01 87.025 .53928 0 .565 .57 .5816
has "f=0.565000 in [0.633305714,"; has ",0.630976811] pattern"; has "f=0.581600 in [0.638811674,"
step "C5: plaice without an upper limit on fishing"
ok "$PY" checks/iv_checks.py 3
ok "$PY" checks/check_part3.py
step "C6: Theorem 5 at every food level (intervals), then linear programmes with an age limit"
ok "$PY" checks/check_thm5_all_food.py
has "Theorem 5 holds for every f"

step "the table in the README, by a program that shares no code with the others"
ok "$PY" checks/example_table.py
step "number of switches and Theorem 2 against linear programmes written from the definition"
ok "$PY" checks/check_lp.py 11
step "Theorem 2 against the switching function, 10000 random cases; mismatches decided at 60 digits"
ok "$T/condcheck" 10000 1 10
if grep '^MISMATCH' "$OUT" > "$T/mm"; then ok "$PY" checks/check_hp.py "$T/mm"; else echo "no mismatches"; fi
step "Theorems 3, 4 and 5, small batch"
ok "$PY" checks/check_thm.py 45 60
step "Lemma 5 (food level)"
ok "$T/check_dz"
step "the smooth birth formula (smooth-births.md)"
ok "$PY" checks/smooth_check.py 4000 12 5
step "the whole population simulated: the example from two starts, the best single size, plaice with an age limit"
ok "$T/simulate" .5837197 1e-5 1 5 .6 0 14 100 .05 5 80 .002 .5 1 .41919 .52653 .71527 2
ok "$T/simulate" .5837197 1e-5 1 5 .6 0 14 100 .05 5 80 .004 .95 .01 .41919 .52653 .71527 2
ok "$T/simulate" .5197732 2e-5 1 5 .6 0 14 100 .05 5 80 .004 .5 1 .5944 2
ok "$T/simulate" .4003691 1e-5 .8333333333 5 .266 .01 3.6 124.2 .25 5 80 .002 .5 1 .398512 2

step "altered statements, which must be rejected"
# An altered envelope power in cert.cpp is NOT in this list.  The program cannot detect it, and the altered bound would even be
# true there (see the comment in cert.cpp).  That one step rests on the argument on paper.
echo "- cert.cpp with births growing like f^3 instead of f^4:"
altered cert.cpp 'c.Bh=I(1)/(r*f*f*f*f)' 'c.Bh=I(1)/(r*f*f*f)'; cxx "$T/alt/cert.cpp" "$T/a1"
rejects 'FAIL at optimum' "$T/a1" 1 5 .6 0 100 .05 200
echo "- Theorem 2 with the threshold x* moved up by one percent:"
altered condcheck.cpp 'xs=(3*k-q)/(1+3*k)' 'xs=1.01*(3*k-q)/(1+3*k)'; cxx "$T/alt/condcheck.cpp" "$T/a2"
rejects 'mismatches [0-9]{2,};' "$T/a2" 3000 1 10
echo "- 'at most two switches are needed':"
altered check_lp.py 'assert len(p)<=4' 'assert len(p)<=3,"more than two switches"'
rejects 'more than two switches' "$PY" "$T/alt/check_lp.py" 11
echo "- Theorem 3 for a plaice-like stock with maturity at half the largest length and ten times the births:"
altered iv_checks.py "plaice(None,'108.858'); " "plaice(None,'1088.58','0.5'); "
rejects 'AssertionError' "$PY" "$T/alt/iv_checks.py" 2
echo "- the closed form for K=M with 2 instead of 324/175:"
altered check_thm.py 'r*m**4<=324/175' 'r*m**4<=2'
rejects 'AssertionError' "$PY" "$T/alt/check_thm.py" 600 1
echo "- the smooth birth formula with at most two sign changes:"
altered smooth_check.py 'assert n<=3 and' 'assert n<=2 and'
rejects 'AssertionError' "$PY" "$T/alt/smooth_check.py" 200 1 5
echo "- the simulation with the third size at .73:"
rejects 'DOES NOT AGREE' "$T/simulate" .5837197 1e-5 1 5 .6 0 14 100 .05 5 80 .004 .5 1 .41919 .52653 .73 2

if [ $MODE = full ]; then
  for f in gain_table mono_m; do cxx checks/$f.cpp "$T/$f"; done
  step "full: 80000 random cases of Theorem 2, all mismatches at 60 digits"
  ok "$T/condcheck" 40000 1 10; grep '^MISMATCH' "$OUT" > "$T/mm" || true
  ok "$T/condcheck" 40000 2 14; grep '^MISMATCH' "$OUT" >> "$T/mm" || true
  if [ -s "$T/mm" ]; then ok "$PY" checks/check_hp.py "$T/mm"; else echo "no mismatches"; fi
  step "full: Theorems 3, 4 and 5"; ok "$PY" checks/check_thm.py
  step "full: general growth laws, 200 linear programmes"; ok "$PY" checks/check_general.py 5 200
  step "full: six switches when the shape conditions are dropped"; ok "$PY" checks/check_many.py
  step "full: best yields at given food levels by linear programmes"; ok "$PY" checks/check_lp_food.py
  step "full: Table 1 of the source"; ok "$PY" checks/table_check.py
  step "full: size of the gain"; ok "$T/gain_table"
  step "full: the maturity size conjecture, 30000 cases"; ok "$T/mono_m" 30000 1 1
  step "full: smooth birth formula"; ok "$PY" checks/smooth_check.py 40000 200 6
else echo; echo "Not run here (use: bash verify.sh full): larger batches, general growth laws, gain table, Table 1 of the source, maturity conjecture."
fi
echo; echo "ALL CHECKS PASSED ($MODE, $SECONDS s)"
