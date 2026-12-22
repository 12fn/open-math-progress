#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$FC/.lake/build/lib/lean"
for pkg in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
exec lean -j1 "${@:-Counterexample.lean}"
