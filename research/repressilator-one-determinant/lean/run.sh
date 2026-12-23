#!/usr/bin/env bash
# Compiles both Lean files in a temporary folder, checks the axioms, replays the results with leanchecker,
# and confirms that three altered versions are rejected. Nothing is downloaded.
# Needs Lean 4.33.1 and a built Mathlib. Set FC to a Lake project that has that Mathlib. Memory: about 5 GB.
# Exit status: 0 passed, 77 not run (no Lean or no Mathlib), 1 failed.
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
PATH="$PATH:$HOME/.elan/bin"
command -v lean > /dev/null || { echo "LEAN NOT RUN: Lean is not installed."; exit 77; }
[ -e "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ] ||
  { echo "LEAN NOT RUN: no built Mathlib found. Set FC to a project that has one."; exit 77; }
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' Repressilator5.lean PropositionC7.lean; then
  echo "A Lean file uses a forbidden word." >&2; exit 1
fi
FC=$(cd "$FC" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp Repressilator5.lean PropositionC7.lean lean-toolchain "$tmp"
LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$tmp"
export LEAN_PATH
cd "$tmp"
lean --version
command -v leanchecker > /dev/null || { echo "leanchecker not found. It comes with the Lean toolchain." >&2; exit 1; }

# compile FILE THEOREM...: no message except the expected axioms of each theorem
compile() {
  local f=$1 t; shift
  lean -j4 -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; echo "$f.lean does not compile." >&2; exit 1; }
  cat "$f.log"
  for t in "$@"; do
    grep -qxF "'$f.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$f.log" ||
      { echo "Unexpected axioms for $t" >&2; exit 1; }
  done
  [ "$(wc -l < "$f.log")" -eq $# ] || { echo "Unexpected Lean messages for $f." >&2; exit 1; }
  leanchecker "$f"
  echo "leanchecker accepts $f"
}
compile Repressilator5 conjecture_fails_n5
compile PropositionC7 example_a example_b

# rejected FILE SED WHAT PATTERN: the altered file must not compile, and the messages must contain PATTERN
rejected() {
  sed "$2" "$1.lean" > Altered.lean
  if cmp -s "$1.lean" Altered.lean; then echo "The altered version is not altered: $3" >&2; exit 1; fi
  if lean -j4 Altered.lean > Altered.log 2>&1; then echo "Lean ACCEPTED: $3" >&2; exit 1; fi
  grep -qE "$4" Altered.log || { head -c 2000 Altered.log; echo "The altered version failed for another reason: $3" >&2; exit 1; }
  echo "rejected by Lean: $3"
}
# The last pattern is the reason Lean must give.
rejected Repressilator5 's|2 / (1 + x (i - 1) ^ 6)|2 / (1 + x (i - 1) ^ 5)|' \
  "five genes with Hill coefficient 5 and the same Jacobian" 'error: Type mismatch'
rejected PropositionC7 '/^theorem b11 /,/^  exact /{s/C 128)/C 129)/;s/det_neg 128 (coeffs 128)/det_neg 129 (coeffs 129)/;}' \
  "the certificate for K = 128 used for K = 129" 'error: Tactic `decide` proved that the proposition'
rejected PropositionC7 '/^theorem a9 /,/^  exact /{s/^theorem a9 : \(.*\) < 0 := by/theorem a9 : 0 < \1 := by/;s/det_neg/det_pos/;}' \
  "example (a) with D_9 > 0" 'error: Tactic `decide` proved that the proposition'
echo "LEAN CHECKS PASSED"
