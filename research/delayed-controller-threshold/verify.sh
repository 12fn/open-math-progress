#!/usr/bin/env bash
# Checks for this page.  No network.  One job at a time.
#   bash verify.sh        the main checks and the altered statements that must be rejected
#   bash verify.sh full   also the first referee's other programs
# Needs g++ and Python 3 with python-flint (another Python: PYTHON=...).  numpy is needed for some checks only.
# Exit codes: 0 all passed, 1 a check failed, 64 unknown argument, 77 a needed tool is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 LC_ALL=C.UTF-8
PY=${PYTHON:-python3}

if [ $# -gt 1 ]; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
case "${1-main}" in
  main) MODE=main ;;
  full) MODE=full ;;
  *) echo "unknown argument: $1 (usage: bash verify.sh [full])" >&2; exit 64 ;;
esac
if ! command -v "$PY" >/dev/null 2>&1; then echo "NOT RUN: Python 3 is missing ($PY). Set PYTHON to a Python 3." >&2; exit 77; fi
if ! command -v g++ >/dev/null 2>&1; then echo "NOT RUN: g++ is missing. The referee's programs are C++; install g++ and try again. The Python programs in checks/ run without it." >&2; exit 77; fi
if ! "$PY" -c 'import flint' 2>/dev/null; then echo "NOT RUN: this Python has no python-flint (pip install python-flint), or set PYTHON. checks/exact.py and audit/prop9.py need no package." >&2; exit 77; fi
NUMPY=yes; "$PY" -c 'import numpy' 2>/dev/null || NUMPY=no
MPMATH=yes; "$PY" -c 'import mpmath' 2>/dev/null || MPMATH=no

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
trap 'echo "FAILED (line $LINENO)" >&2' ERR
OUT=$T/out
SKIPPED=()

step() { echo; echo "[$SECONDS s] $*"; }
fail() { echo "FAILED: $*" >&2; exit 1; }
skip() { SKIPPED+=("$1"); echo "SKIPPED: $1"; }
# ok CMD...: must end with exit code 0.  The last line of its output is shown.
ok() { local rc=0; "$@" >"$OUT" 2>&1 || rc=$?
  if [ $rc -ne 0 ]; then tail -5 "$OUT" >&2; fail "exit code $rc from: $(basename "$1") ${*:2}"; fi
  tail -1 "$OUT" | cut -c1-200; }
# has TEXT: the last output must contain TEXT
has() { grep -qF -- "$1" "$OUT" || { tail -5 "$OUT" >&2; fail "expected in the output: $1"; }; }
# rejects PATTERN CMD...: must end with a nonzero exit code AND say why
rejects() { local pat=$1 rc=0; shift; "$@" >"$OUT" 2>&1 || rc=$?
  [ $rc -ne 0 ] || fail "altered statement was accepted: $(basename "$1") ${*:2}"
  grep -qE -- "$pat" "$OUT" || { tail -5 "$OUT" >&2; fail "stopped for another reason: $(basename "$1") ${*:2}"; }
  grep -E -- "$pat" "$OUT" | head -1 | cut -c1-190; }

step "thresholds for beta = 2, 3 in exact fractions; crossing time (illustration)"
ok "$PY" checks/exact.py
has "proved exactly: 0.662924181547570518 <= g(2) < 0.662924181547570519"
has "proved exactly: 0.749773456616801427 <= g(3) < 0.749773456616801428"
step "eight thresholds from the delay equation, in ball arithmetic"
ok "$PY" checks/certify_dde.py
for d in 0.503302544063884672118 0.584309262453581585892 0.662924181547570518445 0.713356004847695041405 \
         0.749773456616801427004 0.799987804644802028963 0.857142832938191380328 0.909090909090880385430; do
  n=$(grep -o -F -- "$d" "$OUT" | wc -l)
  [ "$n" -eq 2 ] || fail "the digits $d are not in both ends of the bracket"
done
echo "all eight values: the 21 digits agree with both ends of the bracket"
step "error bound on [1,2]: 900 cells"
ok "$PY" checks/certify_bound.py
has "proved on [1,3/2] with c=11/5, 400 cells"
has "proved on [3/2,2] with c=1, 500 cells"
step "the same bound by the first referee's method"
g++ -O2 audit/env.cpp -o "$T/env"
ok "$T/env"
has "c=2.2 certified 400 of 400"
has "c=1 certified 500 of 500"
has "b=2 w=.6635 -> 1 ; w=.6625 -> -1 ; b=1.5 w=.6 -> 1"
step "the spiked history, exact, two programs"
ok "$PY" checks/check_history.py
ok "$PY" audit/prop9.py
step "at the threshold: order in beta, P for beta = 6, constants of Theorem 7"
ok "$PY" checks/check_threshold.py
step "floating-point tests of the claims"
if [ $NUMPY = yes ]; then
  ok "$PY" checks/check_claims.py
  ok "$PY" checks/check_general.py
  ok "$PY" checks/variation.py
else skip "check_claims.py, check_general.py and variation.py (numpy is missing)"; fi

step "altered statements that must be rejected"
rejects "^REJECTED: g\(2\) >=.*overshoots" "$PY" checks/exact.py 2 0.662924181547571518 0.662924181547571519
rejects "^REJECTED: g\(3\) <.*does not overshoot" "$PY" checks/exact.py 3 0.749773456616800427 0.749773456616800428
rejects "^REJECTED: c=1 .*overshoots" "$PY" checks/certify_bound.py 6/5 3/2 300 1
rejects "^REJECTED: c=9/10 .*overshoots" "$PY" checks/certify_bound.py 2 5/2 500 9/10
sed 's|\*(-1)\*\*j/(j+1)|/(j+1)|' checks/certify_dde.py > "$T/certify_dde.py"
cp checks/certify_bound.py "$T/certify_bound.py"
if cmp -s checks/certify_dde.py "$T/certify_dde.py"; then fail "the wrong sign was not planted"; fi
rejects "^REJECTED: the integrator misses the exact value" "$PY" "$T/certify_bound.py"

if [ $MODE = main ]; then
  echo
  echo "Not run here (bash verify.sh full): explore_fixedpoint.py, gen.py, and t1.cpp to t4.cpp with my.cpp (floating point; no proof uses them)."
else
  step "the search program and the first referee's random tests"
  if [ $NUMPY = yes ]; then ok "$PY" checks/explore_fixedpoint.py; else skip "explore_fixedpoint.py (numpy is missing)"; fi
  if [ $NUMPY = yes ] && [ $MPMATH = yes ]; then
    ok "$PY" audit/gen.py
    has "violations beyond trapezoid error 0"
    has "within bounds on 3<=B<63: True"
  else skip "gen.py (needs numpy and mpmath)"; fi
  step "the first referee's integrator (several minutes)"
  printf '#include <cfloat>\nint main(){return LDBL_MANT_DIG<113;}\n' > "$T/ld.cpp"
  g++ "$T/ld.cpp" -o "$T/ld"
  if "$T/ld"; then
    for f in t1 t2 t3 t4; do
      g++ -O2 audit/$f.cpp -o "$T/$f"
      rc=0; "$T/$f" > "$T/$f.out" 2>&1 || rc=$?
      [ $rc -eq 0 ] || fail "$f.cpp ended with exit code $rc"
      cp "$T/$f.out" "$OUT"
      case $f in
        t1) has "b=2 g=0.6629241815475705184452" ;;
        t2) [ "$(grep -c 'violations 0,' "$OUT")" -eq 5 ] || fail "t2.cpp reports a violation" ;;
        t3) [ "$(grep -c 'violations 0;' "$OUT")" -eq 8 ] || fail "t3.cpp reports a violation"
            if grep -qE 'bad [1-9]' "$OUT"; then fail "t3.cpp reports a wrong order"; fi ;;
        t4) has "P(.1875)>=0.480163" ;;
      esac
      if cmp -s "$T/$f.out" audit/$f.log; then echo "$f.cpp: output identical to $f.log"
      else echo "$f.cpp: passed; the output differs from $f.log in some digits"; fi
    done
  else skip "t1.cpp to t4.cpp (they need a 113-bit long double, which this machine does not have)"; fi
fi

echo
if [ ${#SKIPPED[@]} -gt 0 ]; then printf 'Skipped: %s\n' "${SKIPPED[@]}"; fi
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
