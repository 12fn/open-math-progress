#!/usr/bin/env bash
# From lean/. Rebuild every local module from source.
set -euo pipefail
source env.sh
lean --version
lean -j2 -o Planes.olean Planes.lean
python3 transpose.py --check
lean -j2 -o Data.olean Data.lean
lean -j2 -o Verify.olean Verify.lean
report=$(lean -j2 Boxes.lean) || { echo "$report"; exit 1; }
echo "$report"
for name in sixteen lower_bound; do
    grep -Fxq "'Periodic.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$report"
done
