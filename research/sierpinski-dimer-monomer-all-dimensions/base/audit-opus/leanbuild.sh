#!/usr/bin/env bash
# Rebuild a copy of the Lean development inside audit-opus/leanbuild (writes nowhere else).
set -eu
FC=$HOME/lean/formal-conjectures
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH="$PWD/leanbuild"
for path in "$FC"/.lake/packages/*/.lake/build/lib/lean "$FC"/.lake/build/lib/lean; do
    export LEAN_PATH="$LEAN_PATH:$path"
done
export LEAN_NUM_THREADS=2 TMPDIR="$PWD/leanbuild"
for name in Allocation Gasket Entropy Rate Strict Packed Finite Solve; do
    echo "== $name"
    systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 $HOME/.elan/bin/lean -R leanbuild -o "leanbuild/$name.olean" "leanbuild/$name.lean"
done
