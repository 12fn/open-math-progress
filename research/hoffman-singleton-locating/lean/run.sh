#!/bin/bash
set -eu
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH="$PWD"
for pkg in "$FC"/.lake/packages/*; do
    export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
export TMPDIR="$PWD"
ulimit -v 11000000
lean --version
lean -j1 -M8500 -o Graph.olean Graph.lean
lean -j1 -M8500 -o Bounds.olean Bounds.lean
lean -j1 -M8500 Pruning.lean
lean -j1 -M8500 Symmetry.lean
lean -j1 -M8500 Hoffman.lean
