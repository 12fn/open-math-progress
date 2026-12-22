#!/bin/bash
# FC must point to a formal-conjectures checkout with a built Mathlib.
# An optional argument names another Lean file to check.
set -eu
file=$(realpath "${1:-$(dirname "$0")/Weekend.lean}")
command -v lean >/dev/null || export PATH="$HOME/.elan/bin:$PATH"
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_NUM_THREADS=2
if grep -nwE 'sorry|admit|native_decide|axiom|implemented_by|extern' "$file"; then
  echo "FAIL: the file uses a word that is not allowed"; exit 1
fi
lean --version
out=$(lean -j2 "$file" 2>&1) || { echo "$out"; echo "FAIL: Lean reports an error"; exit 1; }
echo "$out"
if echo "$out" | grep -q "sorry"; then echo "FAIL: sorry is used"; exit 1; fi
want="'Weekend.Season.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Weekend.problem3' depends on axioms: [propext, Classical.choice, Quot.sound]
'reserveSlack' does not depend on any axioms"
have=$(echo "$out" | grep "axioms" | sort)
for line in 1 2 3; do
  if ! echo "$have" | grep -qxF "$(echo "$want" | sed -n ${line}p)"; then echo "FAIL: unexpected axiom list"; exit 1; fi
done
echo "PASS. The Lean file compiles, with only the standard axioms."
