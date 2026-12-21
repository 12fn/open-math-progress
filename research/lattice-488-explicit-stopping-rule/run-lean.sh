#!/usr/bin/env bash
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=.
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean "$FC"/.lake/build/lib/lean; do
    LEAN_PATH=$LEAN_PATH:$p
done
exec lean -j3 -s65536 "$@"
