#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
./run --version
for name in Exponent Tree Bound Family Coupons Crossing Threshold Result; do
    echo "Checking $name"
    ./run -o "$name.olean" "$name.lean"
done
audit=$(./run Audit.lean)
printf '%s\n' "$audit"
for thm in path path_index classification mono_step solution refutation example117; do
    grep -qFx "'Randic.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$audit"
done
# Negative control. Change only the last term of the proposed limiting polynomial.
mutant=$(sed 's/+ (16:ℝ)\^x/- (16:ℝ)^x/' Result.lean)
if response=$(./run --stdin <<<"$mutant" 2>&1); then
    echo 'Unexpected acceptance of changed equation' >&2
    exit 1
fi
grep -q 'linarith failed' <<<"$response" || { echo "$response"; exit 1; }
echo 'PASS. Lean rejected the changed equation.'
