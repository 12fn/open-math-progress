#!/usr/bin/env bash
# bash verify.sh           exact arithmetic (standard library only) and Lean
# bash verify.sh PYTHON    also the floating-point searches; PYTHON needs numpy and networkx
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset PYTHONOPTIMIZE
for f in check mutation_test exact_family exact_coord exact_two exact_extra; do
    echo "== $f.py"; python3 -B "$f.py"
done
echo "== audit-codex/audit_check.py"
out=$(python3 -B audit-codex/audit_check.py)
printf '%s\n' "$out"
diff <(printf '%s\n' "$out") audit-codex/audit_check.txt
echo "== Lean"
report=$(bash lean/run.sh) || { printf '%s\n' "$report"; exit 1; }
printf '%s\n' "$report"
for name in shape refutation largest counterexample; do
    grep -Fxq "'TwoMode.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report"
done
echo "All exact and Lean checks passed."
if [ $# -ge 1 ]; then
    cd audit-opus
    for f in crosscheck coord lam_scaling two asym readings fam2; do echo "== $f.py"; "$1" -B "$f.py"; done
    echo "== enumerate_graphs.py"
    "$1" -B enumerate_graphs.py 1,2 1,5 2,2 2,3 2,4 2,5 2,6 2,7 2,8 2,9 2,10 2,11 2,12 3,3 3,4 3,5 3,6 3,7 3,8 3,9 3,10 3,11 3,12 \
        4,4 4,5 4,6 4,7 4,8 4,9 4,10 4,11 5,5 5,6 5,7 5,8 6,6
    echo "Numerical part finished."
fi
