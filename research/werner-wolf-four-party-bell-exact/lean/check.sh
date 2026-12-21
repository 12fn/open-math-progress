#!/usr/bin/env bash
# Run from the workspace root. Rebuild each dependency from source in order.
set -eu
export FC=${FC:-$HOME/lean/formal-conjectures}
for m in Triple Support Peaks Phases Norms Walsh Rows Operator Contractions GHZ; do
  echo "Checking $m"
  lean/run.sh -o "lean/$m.olean" "lean/$m.lean"
done
report=$(lean/run.sh lean/Main.lean)
echo "$report"
grep -Fxq "'Bell.allFour' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report"
