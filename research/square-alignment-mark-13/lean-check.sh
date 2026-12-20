#!/bin/bash
set -euo pipefail
FC=${FC:-"$HOME/lean/formal-conjectures"}
cmp lean-toolchain "$FC/lean-toolchain"
cmp lean-toolchain base/lean/lean-toolchain
lean --version
export LEAN_PATH="$FC/.lake/build/lib/lean"
for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
lean -s 32768 -j1 Witness.lean
lean -j1 Bounds.lean
