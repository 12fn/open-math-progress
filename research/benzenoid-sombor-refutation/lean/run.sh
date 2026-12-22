#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
export LEAN_PATH="$FC/.lake/build/lib/lean"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$lib"; done
lean -j 2 "${1:-Sombor.lean}"
