#!/usr/bin/env bash
# Runs the checks of this page. No network. Nothing is written outside a temporary folder. One job at a time, one core.
#   bash verify.sh        needs Python 3.10 or newer with numpy, scipy, sympy, networkx, mpmath
#                         and python-flint
#   bash verify.sh full   everything: also Theorem 13 for four sites, and one slow altered statement (the bound 4/3 of Theorem 5)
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
for m in numpy scipy sympy networkx mpmath flint; do
  n=$m; if [ "$m" = flint ]; then n=python-flint; fi
  "$PY" -c "import $m" 2>/dev/null || { echo "missing: the Python package $n (nothing was checked)" >&2; exit 77; }
done
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "CHECK FAILED near line $LINENO" >&2' ERR
fail(){ echo "CHECK FAILED: $*" >&2; exit 1; }
step(){ echo; echo "== $*"; }
RAN=0
# run PROGRAM [ARGUMENT]: it asserts its numbers and how often each case was reached; the last line must be CHECK PASSED
run(){
  echo "-- $*"
  "$PY" "checks/$1" "${@:2}" > "$T/out.txt" || fail "$*"
  cat "$T/out.txt"
  [ "$(tail -n 1 "$T/out.txt")" = "CHECK PASSED" ] || fail "$* did not finish"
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
step "Theorem 10: every pair of bonds can gain"
run two_bonds_exact.py
run two_bonds_check.py
step "Theorems 11 and 12: certificates for three sites, and for one inner bond at fixed rates"
run storage_certificates.py
run storage_check.py
step "Theorem 13: one inner bond, small variations, two and three sites"
run one_inner_bond_exact.py
run one_inner_bond_check.py
P=26
if [ "$MODE" = full ]; then
  step "Theorem 13 for four sites"
  run one_inner_bond_exact.py 4
  run one_inner_bond_check.py 4
  P=28
fi
step "Theorem 14: small variations around equal rates"
run equal_rates_exact.py
run equal_rates_check.py
step "Theorem 15, tests of the proof on paper"
run one_store.py
step "Proposition 16: gains for long lines (the last program needs about a minute)"
run pulses_exact.py
run pulses_check.py
run pulses_ball.py
run pulses_ball_check.py
[ "$RAN" -eq "$P" ] || fail "$RAN programs ran, not $P"

step "The numbers in the texts are those of the programs"
# links, DOIs and arXiv numbers are taken out first
for f in README proof CONJECTURES; do sed -E 's/\(https[^)]*\)//g;s/arXiv [0-9.]+//g;s/doi:[^]]*//g' $f.md > "$T/$f.txt"; done
{ grep -ohE '[0-9]+\.[0-9]{4,}' "$T/README.txt"
  grep -ohE '[0-9]{8,}' "$T/README.txt" "$T/proof.txt" "$T/CONJECTURES.txt"
  grep -E '^\| [34567] ' CONJECTURES.md | grep -ohE '[0-9]\.[0-9]{3} %'; } | sort -u > "$T/numbers.txt"
while read -r x; do grep -qF -- "$x" "$T/all.txt" || fail "no program prints $x"; done < "$T/numbers.txt"
K=$(wc -l < "$T/numbers.txt")
[ "$K" -eq 54 ] || fail "$K numbers were compared, not 54"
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
rejects "not positive" checks/two_bonds_exact.py 's/(3,0,-4,0)/(3,0,4,0)/' two_bonds_exact.py "entry and second hop varying in step instead of in turn (Theorem 10)"
rejects "term of degree 0 or 1" checks/certificates/three_sites_all_bonds.json 's/68814120635/68814120636/' storage_certificates.py "the certificate of Theorem 11 with one coefficient changed in the last digit"
rejects "term of degree 0 or 1" checks/certificates/three_sites_all_bonds.json 's|"1/14", "3/28", "3/28", "1/14"|"3/40", "29/280", "29/280", "3/40"|' storage_certificates.py "Theorem 11 with 2.1, 2.9, 2.9, 2.1 instead of 2, 3, 3, 2"
rejects "sum of c_b r_b" checks/certificates/three_sites_all_bonds.json 's|"1/14", "3/28", "3/28", "1/14"|"1/14", "29/280", "29/280", "1/14"|' storage_certificates.py "Theorem 11 with 2.9 instead of 3 and the other numbers kept"
rejects "bound of Theorem 11" checks/storage_certificates.py 's/((2,3,3,2),28)/((2,3,3,2),29)/' storage_certificates.py "Theorem 11 with 29 instead of 28"
rejects "positive coefficients of N" checks/one_inner_bond_exact.py 's/\*(-1)\*\*((i-j)\/\/2%2)//' one_inner_bond_exact.py "Theorem 13 without the alternating signs of the real part"
rejects "a store without a loss" checks/one_store.py 's/sum((t \* r\[k\] for t, r in phases), q(0)) \/ T/min(r[k] for t, r in phases)/' one_store.py "one store compared with the smallest rates instead of the averages"
rejects "maximum flow" checks/one_store.py 's/i + 1, capacity=C)/i + 1, capacity=C + 1)/' one_store.py "the path graph of Theorem 15 with one place too many"
rejects "printed gain" checks/pulses_ball.py "s/5:'0.0032630691'/5:'0.0032630692'/" pulses_ball.py "the gain for five sites too large in the last digit"
W=22
if [ "$MODE" = full ]; then
  rejects "certificate" checks/ceil3.py 's/s.Rational(4,3)\*(d/s.Rational(5,4)*(d/' ceil3.py "Theorem 5 with 5/4 instead of 4/3"
  W=23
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
[ "$C" -eq 27 ] || fail "$C programs in checks/, not 27"
echo "$C programs: yes"

echo
if [ "$MODE" != full ]; then
  echo "NOT RUN in this mode, use \"bash verify.sh full\":"
  echo "  Theorem 13 for four sites (one_inner_bond_exact.py 4 and one_inner_bond_check.py 4), about 20 s and 350 MB"
  echo "  the altered statement of Theorem 5 (5/4 instead of 4/3), about half a minute"
fi
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
