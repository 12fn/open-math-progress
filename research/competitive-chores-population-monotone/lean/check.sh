#!/bin/bash
# FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
lean --version
for f in OneEntry.lean Law.lean; do
  echo "== $f"
  out=$(lean -j2 "$f") || { echo "$out"; echo "FAIL $f"; exit 1; }
  echo "$out"
  if echo "$out" | grep -q "sorry"; then echo "FAIL $f uses sorry"; exit 1; fi
done
echo "PASS. Both Lean files compile."
