#!/bin/bash
set -eu
export FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH="lean:$FC/.lake/build/lib/lean"
for pkg in "$FC"/.lake/packages/*; do
    export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
exec lean -j 3 "$@"
