#!/bin/bash
# FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
lean --version
all=""
for f in Counts Limits Moments all-rates/Algebra all-rates/Scaling; do
  out=$(lean -j2 "$here/$f.lean" 2>&1) || { echo "$out"; echo "FAIL: Lean reports an error in $f.lean"; exit 1; }
  echo "$out"
  all="$all$out
"
done
if echo "$all" | grep -q "sorry"; then echo "FAIL: sorry is used"; exit 1; fi
# Nineteen theorems print their axioms. Only the three standard ones may occur.
count=$(echo "$all" | grep -cE "axioms")
odd=$(echo "$all" | tr '\n' ' ' | grep -oE "depends on axioms: \[[^]]*\]" | tr -d '[],' | sed 's/depends on axioms: //' | tr ' ' '\n' | grep -vxE "propext|Classical.choice|Quot.sound|" || true)
if [ "$count" != 19 ] || [ -n "$odd" ]; then echo "FAIL: unexpected axiom list"; exit 1; fi
echo "PASS. The five Lean files compile, with only the standard axioms."
