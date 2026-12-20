#!/usr/bin/env bash
set -eu
# Run from the project root, with FC set to the supplied Mathlib environment.
: "${FC:?Set FC to the formal-conjectures directory}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=lean
for pkg in "$FC"/.lake/packages/*; do
    export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
exec lean -j2 "${@:-lean/Main.lean}"
