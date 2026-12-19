#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
if test -f "$FC/lean-toolchain"; then
    cmp "$FC/lean-toolchain" lean-toolchain
    export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
else
    export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
fi
export LEAN_PATH=.
lean --version
python3 -B render.py --check
lean -j1 -s65536 -o Piles.olean Piles.lean
lean -j1 -s65536 -o Cases.olean Cases.lean
lean -j1 -s65536 Mutations.lean
