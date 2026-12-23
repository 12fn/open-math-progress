#!/usr/bin/env bash
# Compiles Silence.lean in a temporary folder, checks the axioms, replays the result with leanchecker,
# and confirms that a version with a wrong constant is rejected. Nothing is downloaded.
# Needs Lean 4.33.1 and a built Mathlib. Set FC to a Lake project that has that Mathlib.
# Exit status: 0 passed, 77 not run (no Lean or no Mathlib), 1 failed.
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
PATH="$PATH:$HOME/.elan/bin"
command -v lean > /dev/null || { echo "LEAN NOT RUN: Lean is not installed."; exit 77; }
[ -e "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ] ||
  { echo "LEAN NOT RUN: no built Mathlib found. Set FC to a project that has one."; exit 77; }
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' Silence.lean; then
  echo "The Lean file uses a forbidden word." >&2; exit 1
fi
tmp=$(mktemp -d)
trap 'rm -f -- "$tmp"/Silence.lean "$tmp"/Silence.olean "$tmp"/Silence.log "$tmp"/Altered.lean "$tmp"/Altered.log "$tmp"/lean-toolchain; rmdir -- "$tmp"' EXIT
cp Silence.lean lean-toolchain "$tmp"
LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$tmp"
export LEAN_PATH
cd "$tmp"
lean --version

lean -j2 -o Silence.olean Silence.lean > Silence.log 2>&1 || { cat Silence.log; echo "Silence.lean does not compile." >&2; exit 1; }
cat Silence.log
for t in share_bounds half_lt_share lower_sharp upper_sharp measure_share_bounds; do
  grep -qxF "'Silence.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Silence.log ||
    { echo "Unexpected axioms for $t" >&2; exit 1; }
done
[ "$(wc -l < Silence.log)" -eq 5 ] || { echo "Unexpected Lean messages." >&2; exit 1; }
command -v leanchecker > /dev/null || { echo "leanchecker not found. It comes with the Lean toolchain." >&2; exit 1; }
leanchecker Silence
echo "leanchecker accepts the file"

# Altered statement: in share_bounds, 1 + rho/log(1-rho) becomes 1 + 0.999999 rho/log(1-rho), which is larger and false.
from=$(grep -n '^theorem share_bounds' Silence.lean | cut -d: -f1)
to=$(grep -n '^theorem half_lt_share' Silence.lean | cut -d: -f1)
sed "${from},${to}s|1 + ρ / log (1 - ρ) < share|1 + 0.999999 * ρ / log (1 - ρ) < share|" Silence.lean > Altered.lean
if cmp -s Silence.lean Altered.lean; then echo "The altered version is not altered." >&2; exit 1; fi
if lean -j2 Altered.lean > Altered.log 2>&1; then echo "Lean ACCEPTED the altered version." >&2; exit 1; fi
line=$(sed -n 's/^Altered\.lean:\([0-9]*\):[0-9]*: error.*/\1/p' Altered.log | head -n 1)
if [ -z "$line" ] || [ "$line" -lt "$from" ] || [ "$line" -ge "$to" ]; then
  cat Altered.log; echo "The altered version failed for another reason." >&2; exit 1
fi
echo "rejected by Lean: the lower constant with rho replaced by 0.999999 rho"
echo "LEAN CHECKS PASSED"
