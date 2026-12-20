#!/usr/bin/env bash
set -euo pipefail
FC=${FC:-~/lean/formal-conjectures}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH="lean:$FC/.lake/build/lib/lean"
for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$d"
done
export LEAN_NUM_THREADS=2
lean --version
for name in Cyclic Obstruction; do
    lean -j2 --root=lean -o "lean/$name.olean" "lean/$name.lean"
done
lean -j2 --root=lean lean/History.lean
