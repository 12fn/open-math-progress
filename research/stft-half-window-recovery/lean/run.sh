#!/usr/bin/env bash
# Compiles the five files in a temporary folder and prints the axioms.
# With --damaged, checks instead that Lean rejects an altered factorization.
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
cp ./*.lean lean-toolchain "$tmp"/
cd "$tmp"
export LEAN_PATH="$tmp:$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$FC/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1
if [ "${1:-}" = --damaged ]; then
  sed -E 's/^(def D .*:= !\[)([0-9]+),/\1\20,/' Data.lean > new
  if cmp -s new Data.lean; then echo "nothing was altered" >&2; exit 1; fi
  mv new Data.lean
  { sed '/^theorem kernel/,$d' Kernel.lean; echo "end ST"; } > Test.lean
  lean -j1 -o Data.olean Data.lean
  if out=$(lean -j1 Test.lean 2>&1); then echo "Lean accepted altered data" >&2; exit 1; fi
  case "$out" in
    *'U i k'*) echo "REJECTED: altered factorization" ;;
    *) echo "$out" >&2; exit 1 ;;
  esac
  exit 0
fi
for file in Data Kernel Recovery Fourier Paper; do
  lean -j1 -o "$file.olean" "$file.lean"
done
