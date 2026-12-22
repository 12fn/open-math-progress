#!/bin/bash
# FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean >/dev/null 2>&1; then
  echo "LEAN CHECK NOT RUN: no 'lean' command found. Install Lean with elan and put ~/.elan/bin on PATH." >&2
  exit 1
fi
if [ ! -f "$FC/lean-toolchain" ] || [ ! -d "$FC/.lake/packages/mathlib/.lake/build/lib/lean" ]; then
  echo "LEAN CHECK NOT RUN: no built Mathlib found. Set FC to a formal-conjectures checkout with a built Mathlib." >&2
  exit 1
fi
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
lean --version
if grep -Enw 'sorry|admit|native_decide|axiom|implemented_by|extern' Relay.lean; then
  echo "FAIL: excluded word in Relay.lean" >&2
  exit 1
fi
out=$(lean -j1 Relay.lean) || { echo "$out"; echo "FAIL Relay.lean"; exit 1; }
echo "$out"
for name in success_iff counterexample evaluate integral_counterexample \
    Low.violation Low.bounds1 Low.bounds2 Low.bounds3 \
    Equal.bounds1 Equal.bounds2 Equal.bounds3 Equal.not_quasiconvex; do
  grep -Fxq "'Relay.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$out" ||
    { echo "FAIL: unexpected axiom report for $name" >&2; exit 1; }
done
echo "PASS. Relay.lean compiles and uses only the three standard axioms."
