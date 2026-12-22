#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${FC:?Set FC to a built formal-conjectures checkout}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"
lean --version
for name in Core Volume Result Transport Charts Sampler; do
    lean -j2 -M2300 -o "$work/$name.olean" "$name.lean"
done | tee "$work/axioms"
for name in volume_AG volume_phys ag_phys unique_inverse uniform physical_profile completeness; do
    grep -Fxq "'Sing.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/axioms"
done
