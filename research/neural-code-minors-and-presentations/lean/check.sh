#!/bin/bash
# Compiles the three Lean parts in a temporary folder and compares the axioms used.
# Needs Lean 4.33.1 and a checkout of formal-conjectures with a built Mathlib (variable FC).
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' ./*/*.lean; then
  echo "A forbidden word occurs in a Lean file." >&2
  exit 1
fi
base=$(mktemp -d)
trap 'rm -rf -- "$base"' EXIT
mathlib="$FC/.lake/build/lib/lean"
for package in "$FC"/.lake/packages/*; do
  mathlib="$mathlib:$package/.lake/build/lib/lean"
done
export LEAN_NUM_THREADS=1
(cd "$FC" && lean --version)

build() {   # folder, then its modules in order
  part=$1; shift
  mkdir "$base/$part"
  cp "$part"/*.lean "$FC/lean-toolchain" "$base/$part/"
  : > "$base/$part.out"
  for module in "$@"; do
    (cd "$base/$part" && LEAN_PATH=".:$mathlib" lean -j1 -M 2600 -o "$module.olean" "$module.lean") \
      | tee -a "$base/$part.out"
  done
}

axioms() {  # folder, expected list, then theorem names
  part=$1; want=$2; shift 2
  # Lean may break a long axiom list over several lines, so join lines first.
  tr '\n' ' ' < "$base/$part.out" | tr -s ' ' > "$base/$part.flat"
  for name in "$@"; do
    if ! grep -qF -e "'$name' depends on axioms: [$want]" \
                  -e "'$name' does not depend on any axioms" "$base/$part.flat"; then
      echo "Unexpected axioms or missing theorem: $name" >&2
      exit 1
    fi
  done
  if grep -q 'sorryAx' "$base/$part.out"; then exit 1; fi
  echo "LEAN $part: PASS ($# theorems, no axioms beyond $want)"
}

build intervals Model Base Finite Result
axioms intervals 'propext, Classical.choice, Quot.sound' Neural.profile Neural.counterexample
build presentations Universal Weak
axioms presentations 'propext, Classical.choice, Quot.sound' \
  Neural.classification Neural.chain_complete Neural.chain_no_presentation \
  Neural.jeffs_negative Neural.weak_presentation
build deletion Basic Original MarkSource MarkTarget MarkCopies Examples Reduced IsoTarget IsoMark Deletion
axioms deletion 'propext, Quot.sound' \
  Jeffs.deletion Jeffs.marked_deletion Jeffs.reduced Jeffs.marked_reduced Jeffs.commute \
  Jeffs.iso_loss Jeffs.marked_iso_loss
