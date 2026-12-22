#!/bin/bash
# FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
lean --version
out=$(lean -j2 Shortfall.lean 2>&1) || { echo "$out"; exit 1; }
echo "$out"
if grep -qi "sorry\|error" <<< "$out"; then echo "Lean check failed"; exit 1; fi
grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" <<< "$(tr -s '\n ' ' ' <<< "$out")" ||
  { echo "unexpected axioms"; exit 1; }
