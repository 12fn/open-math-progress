#!/bin/bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH="$FC/.lake/build/lib/lean"
for dir in "$FC"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"; done
export LEAN_NUM_THREADS=2
lean --version
lean -j2 "$@" Coupling.lean
