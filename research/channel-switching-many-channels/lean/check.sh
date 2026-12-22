#!/bin/bash
# FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
lean --version
if grep -Ew 'sorry|admit|axiom|native_decide' Order.lean; then echo "FAIL: proof bypass"; exit 1; fi
out=$(lean -j2 Order.lean 2>&1) || { echo "$out"; echo "FAIL: Lean reports an error"; exit 1; }
echo "$out"
# Seven theorems print their axioms. Only the three standard ones may occur.
want=$(for t in endpoint_max best_destination wait_chord chord_subinterval exchange wait_endpoint closure; do
  echo "'ChannelOrder.$t' depends on axioms: [propext, Classical.choice, Quot.sound]"; done | sort)
have=$(echo "$out" | grep axioms | sort)
if [ "$have" != "$want" ]; then echo "FAIL: unexpected axiom list"; exit 1; fi
# A doubled endpoint bound is false and must be rejected.
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
sed 's/c ≤ k\*(1-β\*(s-u))/2*c ≤ k*(1-β*(s-u))/' Order.lean > "$tmp/Altered.lean"
if cmp -s Order.lean "$tmp/Altered.lean"; then echo "FAIL: nothing was altered"; exit 1; fi
if bad=$(lean -j2 "$tmp/Altered.lean" 2>&1); then echo "FAIL: altered bound accepted"; exit 1; fi
echo "$bad" | grep -q 'linarith failed' || { echo "$bad"; echo "FAIL: unexpected error"; exit 1; }
echo "PASS. Order.lean compiles with only the standard axioms, and the doubled endpoint bound is rejected."
