#!/usr/bin/env bash
# Runs the checks of this page. No network. Nothing is written outside a temporary folder. One job at a time, one core.
#   bash verify.sh        needs Python 3.10 or newer (no packages) and a C++17 compiler
#   bash verify.sh full   everything: also five programs that need the Python packages mpmath and sympy, and a table of 160 cases
#   PYTHON and CXX name another Python or compiler.
# Exit 0: everything passed. 1: a check failed. 64: unknown argument. 77: a tool is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
MODE=${1:-default}
if [ $# -gt 1 ] || { [ "$MODE" != default ] && [ "$MODE" != full ]; }; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
PY=${PYTHON:-python3}; CC=${CXX:-g++}
command -v "$PY" >/dev/null || { echo "missing: $PY" >&2; exit 77; }
"$PY" -c 'import sys; sys.exit(sys.version_info<(3,10))' || { echo "missing: Python 3.10 or newer" >&2; exit 77; }
command -v "$CC" >/dev/null || { echo "missing: a C++ compiler ($CC)" >&2; exit 77; }
if [ "$MODE" = full ]; then
  for m in mpmath sympy; do "$PY" -c "import $m" 2>/dev/null || { echo "missing: the Python package $m" >&2; exit 77; }; done
fi
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "CHECK FAILED near line $LINENO" >&2' ERR
fail(){ echo "CHECK FAILED: $*" >&2; exit 1; }
step(){ echo; echo "== $*"; }
RAN=0
# run PROGRAM [ARGUMENT]: it asserts its numbers and how often each case was reached; the last line must be CHECK PASSED
run(){
  echo "-- $1${2:+ $2}"
  "$PY" "checks/$1" ${2:+"$2"} > "$T/out.txt" || fail "$1"
  cat "$T/out.txt"
  [ "$(tail -n 1 "$T/out.txt")" = "CHECK PASSED" ] || fail "$1 did not finish"
  RAN=$((RAN+1)); cat "$T/out.txt" >> "$T/all.txt"
}

step "The smallest example, from the balance equations, and the picture"
run check_smallest_example.py
run draw_picture.py
step "Theorem A: one example for each N = 3 to 59, and the family N >= 60"
run check_table_convolution.py
run check_table_states.py
run check_markov_chain.py
run family_certificate.py
run family_certificate_3.py
if [ "$MODE" = full ]; then run family_certificate_2.py; fi
step "Theorem B, examples and lemma; Proposition G"
run check_fixed_workloads_1.py
run check_fixed_workloads_2.py
run check_fixed_servers.py
run check_section_9.py
step "Theorem C and the charging stations"
run check_cost_1.py
run check_cost_2.py
run check_charging_price.py
run check_charging_price_2.py
step "Theorem D: the constants, the 101 stations, three stations"
run check_limit_constants.py
run check_limit_constants_2.py
run check_large_loss_exact.py
"$CC" -O2 -std=c++17 -o "$T/direct" checks/check_large_loss_direct.cpp
echo "-- check_large_loss_direct.cpp"
"$T/direct" > "$T/out.txt" || fail "check_large_loss_direct.cpp"
cat "$T/out.txt"
[ "$(tail -n 1 "$T/out.txt")" = "CHECK PASSED" ] || fail "check_large_loss_direct.cpp did not finish"
run check_three_station_loss.py
step "Theorem E, two stations, equal workloads (tests; the proofs are on paper)"
run check_averaged_model.py
run check_two_centres.py
run check_sections_7_8.py
step "Theorem H, at least half: the finite computations of the proof (2 to 39 servers in exact fractions, and twice)"
run check_half_pairs_exact.py
run check_half_pairs_float.py
run check_half_constants.py
step "Theorem H: tests of the steps, also on networks where the rule is not optimal"
run check_half_sections.py
run check_half_end_to_end.py
run check_half_failing_networks.py
step "Theorem I, open against closed, and three rules side by side (tests; the proofs are on paper)"
run check_open_comparison.py
run check_three_rules.py
step "Theorem J, the loss of 169/3169: the inequalities of the proof"
run two_classes_certificate_1.py
if [ "$MODE" = full ]; then run two_classes_certificate_2.py; fi
step "Theorem L, at least 0.7 in the averaged model, and the ceiling 3000/3169"
run averaged_model_certificate.py
run check_averaged_upper_bound.py
if [ "$MODE" = full ]; then run check_averaged_model_0_7.py; fi
step "Theorem P, at most four jobs (tests; the proof is on paper)"
run check_four_jobs.py
if [ "$MODE" = full ]; then run check_four_jobs_algebra.py; fi
step "Theorem Q: four stations where single moves stop too early, exact, for N = 5 to 40 and 41 to 200"
run local_optimum_certificate_1.py
run local_optimum_certificate_2.py
if [ "$MODE" = full ]; then run local_optimum_certificate_41_200.py; else run local_optimum_certificate_41_200.py 200; fi
if [ "$MODE" = full ]; then run check_local_optimum_expansion.py; fi
run check_local_optimum_loss_1.py
run check_local_optimum_loss_2.py
run check_local_optimum_extensions.py
if [ "$MODE" = full ]; then [ "$RAN" -eq 45 ] || fail "$RAN programs ran, not 45"; else [ "$RAN" -eq 40 ] || fail "$RAN programs ran, not 40"; fi

step "The long fractions in README.md and proof.md are those of the programs"
grep -ohE '[0-9]{5,}/[0-9]{5,}' README.md proof.md | sort -u > "$T/fractions.txt"
while read -r x; do grep -qF -- "$x" "$T/all.txt" || fail "no program prints $x"; done < "$T/fractions.txt"
[ "$(wc -l < "$T/fractions.txt")" -eq 11 ] || fail "number of long fractions on the page"
echo "all 11 were found"

step "Altered statements and certificates must be rejected"
N=0
# rejects MESSAGE FILE SED PROGRAM WHAT: in a copy of the page, FILE is altered by SED; PROGRAM must stop with an
# assertion, and MESSAGE must stand in the last lines of the error
rejects(){
  rm -rf -- "$T/page"; mkdir "$T/page"; cp -R checks picture.svg "$T/page/"
  sed -e "$3" "$2" > "$T/page/$2"
  if cmp -s "$2" "$T/page/$2"; then fail "alteration had no effect: $5"; fi
  if "$PY" "$T/page/checks/$4" > "$T/altered.out" 2>&1; then fail "NOT rejected: $5"; fi
  tail -n 1 "$T/altered.out" | grep -q '^AssertionError' || { tail -n 3 "$T/altered.out" >&2; fail "not stopped by an assertion: $5"; }
  tail -n 4 "$T/altered.out" | grep -qF -- "$1" || { tail -n 4 "$T/altered.out" >&2; fail "rejected for another reason: $5"; }
  N=$((N+1)); echo "rejected: $5"
}
S=checks/check_smallest_example.py
rejects "the path of the rule" $S 's/F(108291, 10499365)/F(108292, 10499365)/' check_smallest_example.py "a wrong throughput of (1,2,3) in the smallest example"
rejects "the better allocation" $S 's/((2, 2, 2), F(138338/((2, 1, 3), F(138338/' check_smallest_example.py "(2,1,3) as the best allocation of the smallest example"
rejects "tie" checks/table_N3_59.txt 's/^3 55 56 152 /3 56 56 152 /' check_table_convolution.py "the workloads (56,56,152), which give a tie"
rejects "tg<tb" checks/table_N3_59.txt 's/^4 12 34 65 8 2 2 4 2 3 3/4 12 34 65 8 2 2 4 3 3 2/' check_table_convolution.py "(3,3,2) as the better allocation for N = 4"
rejects "bounds" checks/family_certificate.py 's/^TL=up(tail(5))/TL=0/' family_certificate.py "the certificate for N >= 60 without its tail"
rejects "not certified" checks/family_certificate_3.py 's/((1,3,2),(2,2,2))/((2,2,2),(1,3,2))/' family_certificate_3.py "the family N >= 60 with one inequality turned round"
rejects "beaten" checks/check_section_9.py 's/rho = (1 - D(1) \/ (N \* N), D(2), D(2)); memo/rho = (D(1), D(2), D(2)); memo/' check_section_9.py "Proposition G with the first workload equal to 1"
rejects "printed profits" checks/check_charging_price.py 's/429954332/429954333/' check_charging_price.py "a wrong profit for (2,2) chargers"
rejects '"0.7102"' checks/check_three_station_loss.py 's/"0.7102"/"0.7202"/;s/"the loss"/"the loss, not \\"0.7102\\""/' check_three_station_loss.py "a loss of 0.72 % with three stations"
rejects "strict" checks/check_sections_7_8.py 's/if a > 1 and b > 1 and min(a, b) <= N:/if a > 1 and b > 1:/' check_sections_7_8.py "strict concavity without the condition on N"
rejects "picture.svg is not the drawing" picture.svg 's/>(1,2,3)</>(1,3,2)</;s/(1,2,3)/(1,3,2)/' draw_picture.py "another allocation in the picture"
rejects "one server: the ratio r_s rises" checks/check_half_sections.py 's/^K = Q(2)$/K = Q(19, 10)/' check_half_sections.py "the Pair Lemma for one server with 1/1.9 in place of 1/2"
rejects "the root y_a" checks/check_half_pairs_exact.py 's/return mean < 2 \* mass \* y/return 10 * mean < 21 * mass * y/' check_half_pairs_exact.py "a wrong root y_a (of L = 2.1 y) in the exact computation"
rejects "coupling table: a wrong rate" checks/check_half_sections.py 's/(1, 0, 1): \[("XZ", d1)\]/(1, 0, 1): [("X", d1)]/' check_half_sections.py "a wrong entry in the coupling table of Lemma 4"
rejects "the factor, for 101 stations" checks/check_half_failing_networks.py 's/^FACTOR = Q(1, 2)/FACTOR = Q(96, 100)/' check_half_failing_networks.py "a guarantee of 0.96 in place of 1/2"
rejects "the exchange step" checks/check_half_failing_networks.py 's/LIGHT = Q(1, 2)/LIGHT = Q(1)/' check_half_failing_networks.py "the exchange step with rho_j T < b in place of b/2"
rejects "TH_N <= (N/y*_N) lam_N" checks/check_open_comparison.py 's/^SLACK = Q(1) /SLACK = Q(99, 100) /' check_open_comparison.py "the upper bound of Theorem I, lowered by one percent"
rejects "the limit of the loss" checks/two_classes_certificate_1.py 's/F(169,3169)/F(170,3169)/' two_classes_certificate_1.py "a limit loss of 170/3169 in place of 169/3169"
rejects "a case fails" checks/averaged_model_certificate.py 's/^th=F(7,10)/th=F(705,1000)/' averaged_model_certificate.py "0.705 in place of 0.7 in the averaged model"
rejects "B is not better" checks/table_local_optima_N5_40.txt 's/^\(5 .*\) 1824\/1000/\1 1842\/1000/' local_optimum_certificate_1.py "the workload 1.842 in place of 1.824 in the example with five jobs"
rejects "a single move is not worse" checks/table_local_optima_N5_40.txt 's/^5 370\/1000/5 360\/1000/' local_optimum_certificate_2.py "the workload 0.36 in place of 0.37 in the same example"
rejects "('B is not better', 5)" checks/local_optimum_certificate_1.py 's/assert a<b,/assert a>=b,/' local_optimum_certificate_1.py "\"no single move helps, so it is best\" for five jobs"
[ "$N" -eq 22 ] || fail "not all alterations were tried"
echo "$N alterations rejected"

step "Every program refuses python -O, which would switch the checks off, and refuses unknown arguments"
P=0
for f in checks/*.py; do
  if "$PY" -O "$f" > "$T/o.txt" 2>&1; then fail "$f runs with python -O"; fi
  grep -qF 'do not run with -O' "$T/o.txt" || fail "$f does not refuse python -O"
  if "$PY" "$f" nonsense > "$T/o.txt" 2>&1; then fail "$f accepts an unknown argument"; fi
  grep -qF 'unknown argument' "$T/o.txt" || fail "$f does not name the unknown argument"
  P=$((P+1))
done
if "$T/direct" nonsense > "$T/o.txt" 2>&1; then fail "the C++ program accepts an unknown argument"; fi
[ "$P" -eq 45 ] || fail "$P programs in checks/, not 45"
echo "$P programs and the C++ program: yes"

echo
[ "$MODE" = full ] || echo "Not run in this mode: five second checks that need mpmath or sympy (family_certificate_2.py, two_classes_certificate_2.py, check_averaged_model_0_7.py, check_four_jobs_algebra.py, check_local_optimum_expansion.py), and the examples of Theorem Q for N = 41 to 199."
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
