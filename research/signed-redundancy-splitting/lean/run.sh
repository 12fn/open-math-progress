#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if [[ -z "${FC:-}" || ! -f "$FC/lean-toolchain" || ! -d "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
    echo 'SKIP Lean proofs (set FC to a formal-conjectures checkout with built Mathlib)'
    exit 0
fi
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
if ! command -v lean >/dev/null; then
    echo 'SKIP Lean proofs (Lean is missing)'
    exit 0
fi
# Avoid triggering a download through an elan proxy.
if command -v elan >/dev/null && ! elan toolchain list | grep -Fq "$ELAN_TOOLCHAIN"; then
    echo "SKIP Lean proofs (no installed $ELAN_TOOLCHAIN toolchain)"
    exit 0
fi
build=$(mktemp -d)
trap 'for artifact in "$build"/Signed.*; do if [[ -f "$artifact" ]]; then unlink "$artifact"; fi; done; rmdir "$build"' EXIT
export LEAN_PATH="$build:$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*; do LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
export LEAN_NUM_THREADS=1
lean --version
lean -j1 -o "$build/Signed.olean" Signed.lean
lean -j1 Open.lean
