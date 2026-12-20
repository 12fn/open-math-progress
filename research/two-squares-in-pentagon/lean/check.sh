#!/bin/bash
# Run from the problem directory. Rebuild every local module in dependency order.
set -euo pipefail
export FC="${FC:-$HOME/lean/formal-conjectures}"
test "$(cat "$FC/lean-toolchain")" = leanprover/lean4:v4.33.1
modules=(Constants Bounds Model Dual Symmetry Upper Plane Pentagon Optimum)
for name in "${modules[@]}"; do rm -f "lean/$name.olean"; done
lean/run.sh --version
output=$(lean/build.sh "${modules[@]}" | tee >(cat >&2))
for thm in optimum exact_result; do
  grep -Fxq "'Pent.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$output"
done
echo "OK: rebuilt all proofs and checked axiom lists"
