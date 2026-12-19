#!/bin/bash
# Use the existing prebuilt dependencies read-only. Rebuild all local modules.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
./run --version
for m in Base Calculus Theta Gauss Product Extract Series Main; do
  echo "Checking $m.lean"
  ./run -o ".build/$m.olean" "$m.lean" | tee ".build/$m.log"
done
for name in conjecture71 reflected; do
  grep -Fxq "'OC.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" .build/Main.log
done
# Negative control. Keep the same polynomial proof but change the first witness.
sed '/^lemma row2/,$d;s/4+2\*u\^8/3+2*u^8/' Extract.lean > .build/Bad.input
echo 'end OC' >> .build/Bad.input
if ./run --stdin < .build/Bad.input > .build/Bad.log 2>&1; then
  echo 'ERROR: corrupted witness compiled' >&2
  exit 1
fi
grep -Fq 'error: `grind` failed' .build/Bad.log
echo 'Lean rejected the corrupted row 1 witness.'
