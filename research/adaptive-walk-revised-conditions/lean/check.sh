#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' -- *.lean; then
    exit 1
fi
for module in CoreWalk Field Moments Spatial; do
    bash run.sh -o "$module.olean" "$module.lean"
done
report=$(bash run.sh Result.lean)
printf '%s\n' "$report"
for theorem in counterexample raw_edge; do
    grep -Fqx "'Walk.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$report"
done
