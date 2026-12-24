#!/usr/bin/env bash
# usage: FC=/path/to/project bash check.sh [altered]
# Compiles both files in the Lean project FC (Lean 4.33.1 with a built Mathlib v4.33.1), prints the axioms of the four theorems, and
# fails on an error, on a forbidden word (sorry, native_decide, axiom, ...) and on any axiom besides the three standard ones.
# "altered" also requires that four altered copies are rejected. Below 6 GB; about 15 seconds, with "altered" about 45.
# Exit 0: passed. 1: a check failed. 64: unknown argument. 77: Lean or the project is missing.
set -euo pipefail
cd "$(dirname "$0")"
if [ $# -gt 1 ] || { [ $# -eq 1 ] && [ "$1" != altered ]; }; then echo "usage: FC=/path/to/project bash check.sh [altered]" >&2; exit 64; fi
PATH="$HOME/.elan/bin:$PATH"
if [ -z "${FC:-}" ] || [ ! -f "${FC:-}/lean-toolchain" ]; then echo "missing: set FC to a Lean 4.33.1 project with a built Mathlib" >&2; exit 77; fi
command -v lake >/dev/null || { echo "missing: lake" >&2; exit 77; }
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
WORDS='sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|debug|macro|macro_rules|notation|elab|syntax|instance|opaque|set_option|run_cmd|eval'
STD='depends on axioms: [propext, Classical.choice, Quot.sound]'
words(){ if grep -nwE "$WORDS" "$1"; then echo "forbidden word"; return 1; fi; }
# lean FILE THEOREM...: FILE compiles, and Lean prints exactly one axiom line per theorem, with the three standard axioms
lean(){
  local file t; file=$(realpath "$1"); shift
  if ! (cd "$FC" && lake env lean "$file") > "$T/out" 2>&1; then echo "does not compile"; return 1; fi
  if grep -qE "error|sorry" "$T/out"; then echo "error or sorry in the output"; return 1; fi
  for t in "$@"; do grep -qxF "'$t' $STD" "$T/out" || { echo "axioms of $t are not the standard ones"; return 1; }; done
  if [ "$(grep -c "depends on axioms" "$T/out")" -ne $# ]; then echo "unexpected number of axiom lines"; return 1; fi
  grep "depends on axioms" "$T/out"
}
A=(Feldman.greedy_optimal Feldman.one_good_arm Feldman.one_bad_arm)
B=(FeldmanOdds.greedy_optimal)
words Feldman.lean || { echo "FAILED" >&2; exit 1; }
words FeldmanOdds.lean || { echo "FAILED" >&2; exit 1; }
lean Feldman.lean "${A[@]}" || { cat "$T/out"; echo "FAILED: Feldman.lean" >&2; exit 1; }
lean FeldmanOdds.lean "${B[@]}" || { cat "$T/out"; echo "FAILED: FeldmanOdds.lean" >&2; exit 1; }
# reject REASON FILE SED WHAT THEOREM...: the altered copy must fail in lean() for that reason (the word test is left out here)
reject(){
  local why=$1 file=$2 ed=$3 what=$4 msg; shift 4
  sed -e "$ed" "$file" > "$T/Altered.lean"
  if cmp -s "$file" "$T/Altered.lean"; then echo "FAILED: alteration had no effect: $what" >&2; exit 1; fi
  if msg=$(lean "$T/Altered.lean" "$@"); then echo "FAILED: NOT rejected: $what" >&2; exit 1; fi
  if [ "$msg" != "$why" ]; then echo "FAILED: rejected for another reason ($msg): $what" >&2; exit 1; fi
  echo "rejected: $what"
}
if [ "${1:-}" = altered ]; then
  reject "does not compile" Feldman.lean 's/s \* post f g π w l j ≤ s \* post f g π w l (π l)/s * post f g π w l (π l) ≤ s * post f g π w l j/' "the rule turned round" "${A[@]}"
  reject "does not compile" Feldman.lean 's/if i = j then bern α else bern β/if i = j then bern β else bern α/' "the two winning chances exchanged" "${A[@]}"
  reject "does not compile" FeldmanOdds.lean 's/(hc : ∀ r, 0 ≤ c r)/(hc : ∀ r, 0 ≤ c (r + 2))/' "a negative weight allowed for 'exactly one good arm'" "${B[@]}"
  reject "error or sorry in the output" Feldman.lean 's/exact BV_le_V n π. w z u$/sorry/' "a gap in the proof" "${A[@]}"
fi
echo "LEAN CHECK PASSED"
