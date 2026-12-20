#!/bin/sh
# From the project root, with FC pointing at formal-conjectures.
set -eu
: "${FC:?set FC to your Lean 4.33.1 formal-conjectures tree}"
ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
LEAN_PATH=lean
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
export ELAN_TOOLCHAIN LEAN_PATH
lean -j2 lean/Cdr.lean
lean -j2 lean/Bits.lean
