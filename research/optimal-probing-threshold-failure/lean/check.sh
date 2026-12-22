#!/bin/bash
# FC must point to a formal-conjectures checkout with a built Mathlib.
# An optional argument names another Lean file to check.
set -eu
file=$(realpath "${1:-$(dirname "$0")/Sampling.lean}")
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
lean --version
out=$(lean -j2 "$file" 2>&1) || { echo "$out"; echo "FAIL: Lean reports an error"; exit 1; }
echo "$out"
if echo "$out" | grep -q "sorry"; then echo "FAIL: sorry is used"; exit 1; fi
# Four theorems print their axioms. Only the three standard ones may occur.
want=""
for t in cost_limit cost_reversal reversal satisfies; do
  want="$want'Sampling.$t' depends on axioms: [propext, Classical.choice, Quot.sound]
"
done
have=$(echo "$out" | grep "axioms" | LC_ALL=C sort)
if [ "$have" != "$(printf '%s' "$want" | LC_ALL=C sort)" ]; then echo "FAIL: unexpected axiom list"; exit 1; fi
echo "PASS. The Lean file compiles, with only the standard axioms."
