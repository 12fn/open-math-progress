#!/usr/bin/env bash
# Kernel check of the proof, plus an audit of its assumptions and a negative test.
set -euo pipefail
cd "$(dirname "$0")"
if grep -Enw 'sorry|admit|native_decide|axiom|implemented_by|extern' Latin.lean; then
  echo "Forbidden token in Latin.lean" >&2
  exit 1
fi
./run.sh --version | grep -F 'Lean (version 4.33.1,'
report=$(./run.sh -DwarningAsError=true Latin.lean) || { echo "$report" >&2; exit 1; }
printf '%s\n' "$report"
grep -Fxq "'Latin.conjecture_6_2' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$report"
if failure=$(sed 's/exact padded_mono μ positive hk hk\x27/exact Nat.le_refl _/' Latin.lean |
             ./run.sh -DwarningAsError=true --stdin 2>&1); then
  echo "Corrupt proof was accepted" >&2
  exit 1
fi
if ! grep -iq 'type mismatch' <<<"$failure"; then
  echo "$failure" >&2
  exit 1
fi
echo "PASS: Lean rejected the reflexivity substitution"
