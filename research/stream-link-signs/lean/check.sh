#!/bin/bash
set -eu
FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH="$PWD/lean:$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
export LEAN_NUM_THREADS=2
exec lean -j2 "$@"
