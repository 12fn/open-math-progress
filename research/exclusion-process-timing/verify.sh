#!/usr/bin/env bash
# Runs the checks of this page. No network. Nothing is written outside a temporary folder. One job at a time, one core.
#   bash verify.sh        needs Python 3.10 or newer with numpy, scipy, sympy, networkx and mpmath
#   bash verify.sh full   everything: also one slow altered statement (the bound 4/3 of Theorem 5)
#   PYTHON names another Python.
# Exit 0: everything passed. 1: a check failed. 64: unknown argument. 77: a tool is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
MODE=${1:-default}
if [ $# -gt 1 ] || { [ "$MODE" != default ] && [ "$MODE" != full ]; }; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
PY=${PYTHON:-python3}
command -v "$PY" >/dev/null || { echo "missing: $PY" >&2; exit 77; }
"$PY" -c 'import sys; sys.exit(sys.version_info<(3,10))' || { echo "missing: Python 3.10 or newer" >&2; exit 77; }
for m in numpy scipy sympy networkx mpmath; do
  "$PY" -c "import $m" 2>/dev/null || { echo "missing: the Python package $m (nothing was checked)" >&2; exit 77; }
done
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "CHECK FAILED near line $LINENO" >&2' ERR
fail(){ echo "CHECK FAILED: $*" >&2; exit 1; }
step(){ echo; echo "== $*"; }
RAN=0
# run PROGRAM: it asserts its numbers and how often each case was reached; the last line must be CHECK PASSED
run(){
  echo "-- $1"
  "$PY" "checks/$1" > "$T/out.txt" || fail "$1"
  cat "$T/out.txt"
  [ "$(tail -n 1 "$T/out.txt")" = "CHECK PASSED" ] || fail "$1 did not finish"
  RAN=$((RAN+1)); cat "$T/out.txt" >> "$T/all.txt"
}

step "The example with three sites: from the definition, the picture, and three rigorous programs"
run three_site_example.py
run draw_picture.py
run cert_L3.py
run cert2_L3.py
run nonneg_bounds.py
step "Entry and exit vary together (Example 4a and Theorem 8)"
run certify_entry_exit.py
step "Theorem 5, the bound 4/3"
run ceil3.py
step "Theorem 6 and Proposition 7, exact coefficients"
run cert_small.py
step "Tests of the proofs on paper: Theorems 2, 3, 4 and 9"
run check_ext.py
run check_L2.py
run check_entry.py
run time_reversal.py
step "Larger gains found by search, with rigorous bounds"
run searched_examples.py
[ "$RAN" -eq 13 ] || fail "$RAN programs ran, not 13"

step "The numbers in the texts are those of the programs"
# links and arXiv numbers are taken out first
for f in README proof CONJECTURES; do sed -E 's/\(https[^)]*\)//g;s/arXiv [0-9.]+//g' $f.md > "$T/$f.txt"; done
{ grep -ohE '[0-9]+\.[0-9]{4,}' "$T/README.txt"
  grep -ohE '[0-9]{8,}' "$T/README.txt" "$T/proof.txt" "$T/CONJECTURES.txt"
  grep -E '^\| [345] ' CONJECTURES.md | grep -ohE '[0-9]\.[0-9]{3} %'; } | sort -u > "$T/numbers.txt"
while read -r x; do grep -qF -- "$x" "$T/all.txt" || fail "no program prints $x"; done < "$T/numbers.txt"
K=$(wc -l < "$T/numbers.txt")
[ "$K" -eq 49 ] || fail "$K numbers were compared, not 49"
echo "all $K were found"

step "Altered statements and programs must be rejected"
N=0
# rejects MESSAGE FILE SED PROGRAM WHAT: in a copy of the page, FILE is altered by SED; PROGRAM must stop with an
# assertion, and MESSAGE must stand in the last line of the error
rejects(){
  rm -rf -- "$T/page"; mkdir "$T/page"; cp -R checks picture.svg "$T/page/"
  sed -e "$3" "$2" > "$T/page/$2"
  if cmp -s "$2" "$T/page/$2"; then fail "alteration had no effect: $5"; fi
  if "$PY" "$T/page/checks/$4" > "$T/altered.out" 2>&1; then fail "NOT rejected: $5"; fi
  tail -n 1 "$T/altered.out" | grep -q '^AssertionError' || { tail -n 3 "$T/altered.out" >&2; fail "not stopped by an assertion: $5"; }
  tail -n 1 "$T/altered.out" | grep -qF -- "$1" || { tail -n 4 "$T/altered.out" >&2; fail "rejected for another reason: $5"; }
  N=$((N+1)); echo "rejected: $5"
}
rejects "J_per > J_av" checks/certify_entry_exit.py 's/10000 56/2000 56/g;s/F(10000), F(56)/F(2000), F(56)/' certify_entry_exit.py "a gain from entry and exit with a first hop of rate 2000 instead of 10000"
rejects "J_av" checks/certify_entry_exit.py 's/F(14924579530000/F(14924579530001/' certify_entry_exit.py "a wrong current at the averaged rates in Example 4a"
rejects "longer lines" checks/certify_entry_exit.py 's/Lam = 10\*\*6/Lam = 10**5/' certify_entry_exit.py "Theorem 8 with rate 10^5 on the added bonds"
rejects "J_av" checks/cert2_L3.py 's/F(645,2278)/F(646,2278)/' cert2_L3.py "a wrong current at the averaged rates in Theorem 1"
rejects "gain at L=3" checks/cert2_L3.py 's/F(399,10\*\*6)/F(400,10**6)/' cert2_L3.py "a gain of 0.0400 % in Theorem 1"
rejects "overlap" checks/cert_L3.py 's/sum(min(M\[i\]/sum(max(M[i]/' cert_L3.py "the overlap of Theorem 2 with the largest instead of the smallest entry"
rejects "loss" checks/cert_L3.py 's/loss=F(1,4)/loss=F(1,16)/' cert_L3.py "the loss for longer lines four times too small"
rejects "exact coefficients" checks/cert_small.py 's/return -dot(gv,y)\/2/return -dot(gv,y)/' cert_small.py "Proposition 7 without the factor 1/2"
rejects "E>=F^2 tau" checks/check_L2.py 's/r>1-1e-10/r>1+1e-2/' check_L2.py "the inequality for two sites with a constant 1 % larger"
rejects "reversal of paths" checks/time_reversal.py 's/\[L - k for k in reversed(w)\]/[k for k in reversed(w)]/' time_reversal.py "time reversal of paths without turning the line round"
rejects "gain found by search" checks/searched_examples.py 's/"all", 263/"all", 264/' searched_examples.py "a larger gain with five sites than the schedule has"
rejects "occupations" checks/three_site_example.py 's/0.4337 0.7638 0.2831/0.4338 0.7638 0.2831/' three_site_example.py "another occupation in the table of the README"
rejects "picture.svg is not the drawing" picture.svg 's/>phase 1</>phase 2</' draw_picture.py "a wrong label in the picture"
W=13
if [ "$MODE" = full ]; then
  rejects "certificate" checks/ceil3.py 's/s.Rational(4,3)\*(d/s.Rational(5,4)*(d/' ceil3.py "Theorem 5 with 5/4 instead of 4/3"
  W=14
fi
[ "$N" -eq "$W" ] || fail "not all alterations were tried"
echo "$N alterations rejected"

step "Every program refuses python -O, which would switch the checks off, and refuses unknown arguments"
C=0
for f in checks/*.py; do
  if "$PY" -O "$f" > "$T/o.txt" 2>&1; then fail "$f runs with python -O"; fi
  grep -qF 'do not run with -O' "$T/o.txt" || fail "$f does not refuse python -O"
  if "$PY" "$f" nonsense > "$T/o.txt" 2>&1; then fail "$f accepts an unknown argument"; fi
  grep -qF 'unknown argument' "$T/o.txt" || fail "$f does not name the unknown argument"
  C=$((C+1))
done
[ "$C" -eq 14 ] || fail "$C programs in checks/, not 14"
echo "$C programs: yes"

echo
[ "$MODE" = full ] || echo "Not run in this mode: the altered statement of Theorem 5 (5/4 instead of 4/3), about half a minute."
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
