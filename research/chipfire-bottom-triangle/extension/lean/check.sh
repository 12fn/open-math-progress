#!/bin/bash
# Rebuild and check the whole Lean development from scratch. Mathlib comes from the read-only checkout FC.
# ChipFireCore/ChipFireModel/ChipFire are verbatim copies of ../../lean; ChipFire2 is new.
set -e
D="$(cd "$(dirname "$0")" && pwd)"
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
export PATH=$HOME/.elan/bin:$PATH
if [ "$1" != "quick" ]; then rm -rf "$D/olean"; fi
mkdir -p "$D/olean"
echo "forbidden-token scan (expect no lines):"
grep -n -w -E "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque" "$D"/*.lean | grep -v "#print axioms" || true
cd "$FC"
for m in ChipFireCore ChipFireModel ChipFire ChipFire2; do
  if [ "$1" = "quick" ] && [ -f "$D/olean/$m.olean" ] && [ "$m" != "ChipFire2" ]; then continue; fi
  echo "== $m"
  nice lake env bash -c "LEAN_PATH=$D/olean:\$LEAN_PATH lean --root=$D $D/$m.lean -o $D/olean/$m.olean"
done
