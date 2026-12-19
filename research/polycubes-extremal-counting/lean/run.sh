#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH="${CHECK_BUILD:-$PWD}:$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*; do
    export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
export LEAN_NUM_THREADS=1
lean -j1 "$@"
