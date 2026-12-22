#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if [[ -z ${FC:-} || ! -d "$FC/.lake/packages/mathlib/.lake/build/lib/lean" ]]; then
    echo 'SKIP Lean. Set FC to a formal-conjectures checkout with prebuilt Mathlib.'
    exit 0
fi
# Avoid automatic downloads through the elan proxy.
compiler=$(command -v lean || true)
if [[ -n $compiler && -e "$HOME/.elan/bin/elan" && $compiler -ef "$HOME/.elan/bin/elan" ]]; then
    compiler="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.33.1/bin/lean"
fi
if [[ ! -x $compiler ]]; then
    echo 'SKIP Lean. No installed Lean 4.33.1 compiler found.'
    exit 0
fi
"$compiler" --version
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"$scratch"
for unit in Count Model Shape Classify Threshold Multiplicity Rank Main; do
    "$compiler" -j2 -M4000 -o "$scratch/$unit.olean" "$unit.lean"
done
