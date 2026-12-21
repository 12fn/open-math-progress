#!/usr/bin/env bash
# Run from the workspace root. Rebuild each local module before importing it.
set -euo pipefail
units=(Basic Forces Rows Cells Complete Count Formula Index Lower Dissect Volume Rule Strict Supports Theorem Statement)
for name in "${units[@]}"; do
  rm -f "lean/$name.olean"
done
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' lean/*.lean; then
  echo "Unexpected declaration or tactic" >&2
  exit 1
fi
bash lean/run.sh "${units[@]}" | awk '
{print}
 /depends on axioms/ {
    if ($0 !~ /\[propext, Classical.choice, Quot.sound\]$/) bad=1
    if ($0 ~ /Cel.conjecture_one/) seen=1
 }
 END { if (!seen || bad) exit 1 }
'
