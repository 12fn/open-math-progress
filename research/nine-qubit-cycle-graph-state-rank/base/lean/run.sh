#!/usr/bin/env bash
set -eu
: "${FC:?set FC to the formal-conjectures checkout}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=lean
for dir in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
exec lean -j 2 "${@:-lean/Bounds.lean}"
