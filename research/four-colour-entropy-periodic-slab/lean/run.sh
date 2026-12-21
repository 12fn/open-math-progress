#!/bin/sh
set -eu
FC=${FC:-"$HOME/lean/formal-conjectures"}
LEAN_PATH=""
for d in "$FC"/.lake/packages/*/.lake/build/lib/lean "$FC"/.lake/build/lib/lean; do
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$d"
done
export LEAN_PATH
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
exec lean -j3 "$@"
