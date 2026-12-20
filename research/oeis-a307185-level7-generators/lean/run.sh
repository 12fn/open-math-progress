#!/usr/bin/env bash
# Run from the task directory. Use FC as a read-only source of the toolchain and packages.
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
export LEAN_NUM_THREADS=2
export LEAN_PATH=lean
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
toolchain=$(cat "$FC/lean-toolchain")
systemd-run --user --scope -q -p MemoryMax=6G lean "+$toolchain" -j2 -R lean -o lean/Table.olean lean/Table.lean
systemd-run --user --scope -q -p MemoryMax=6G lean "+$toolchain" -j2 lean/Count.lean
