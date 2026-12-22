#!/bin/bash
# Compiles the Lean files from source. FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"
lean --version
if grep -Ew 'sorry|admit|axiom|native_decide' *.lean; then echo "FAIL: proof bypass"; exit 1; fi
# Mutations.lean proves that an altered gain and an altered stationary mass are rejected.
for mod in Inventory Flow Data Values Mutations Result; do
  echo "Checking $mod.lean"
  lean -j1 -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.out" 2>&1 || { cat "$tmp/$mod.out"; echo "FAIL: $mod"; exit 1; }
  cat "$tmp/$mod.out"
done
# The two final theorems print their axioms. Only the three standard ones may occur.
want=$(for t in counterexample conjecture_false; do
  echo "'Inventory.$t' depends on axioms: [propext, Classical.choice, Quot.sound]"; done | sort)
have=$(grep axioms "$tmp/Result.out" | sort)
if [ "$have" != "$want" ]; then echo "FAIL: unexpected axiom list"; exit 1; fi
# Not needed for the proof: the data files are what the generators produce.
python3 -B ../checks/make_certificate.py > "$tmp/certificate.json"
cmp ../checks/certificate.json "$tmp/certificate.json"
(cd ../checks && python3 -B ../lean/export.py "$tmp/Values.lean") > "$tmp/Data.lean"
cmp Data.lean "$tmp/Data.lean"
cmp Values.lean "$tmp/Values.lean"
echo "PASS. All Lean files compile with only the standard axioms."
