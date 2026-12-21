#!/usr/bin/env bash
set -eu
FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH="lean"
for d in "$FC"/.lake/packages/*; do
    export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
exec lean -j2 "$@"
