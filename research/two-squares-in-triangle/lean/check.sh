#!/usr/bin/env bash
# Rebuild all local dependencies from source. No lake project writes.
set -euo pipefail
cd "$(dirname "$0")"
for name in Geometry Box Squares Upper; do
    ./run.sh -o "$name.olean" "$name.lean"
done
report=$(./run.sh Main.lean)
printf '%s\n' "$report"
for thm in optimum equality_sides equality_layout; do
    grep -Fxq "'Packing.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report"
done
