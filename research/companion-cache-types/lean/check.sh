#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
FC=${FC:-$HOME/lean/formal-conjectures}
version=$(cat lean-toolchain)
if ! command -v lean >/dev/null; then
  echo 'SKIP Lean (lean missing)'
  exit 0
fi
if command -v elan >/dev/null && [[ "$(command -v lean)" == "$HOME/.elan/bin/lean" ]] &&
    ! elan toolchain list | grep -Fq "$version"; then
  echo "SKIP Lean ($version is not installed)"
  exit 0
fi
if [[ ! -f "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Fintype/Card.olean" ]]; then
  echo 'SKIP Lean (set FC to a formal-conjectures checkout with built Mathlib)'
  exit 0
fi
export LEAN_PATH="$FC/.lake/build/lib/lean"
for dir in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$dir"
done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ./*.lean lean-toolchain "$work/"
cd "$work"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version
for f in Model Lazy Upper Lower Ratio; do
  lean -j 1 -o "$f.olean" "$f.lean"
done
