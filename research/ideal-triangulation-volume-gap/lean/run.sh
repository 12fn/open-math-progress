#!/bin/bash
set -eu
python3 -B "$(dirname "$0")/link.py"
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=.
for path in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
export LEAN_NUM_THREADS=1
lean -j1 Gap.lean
lean -j1 Bounds.lean
