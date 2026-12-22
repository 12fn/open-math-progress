#!/bin/bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
LEAN_PATH=
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"
done
export LEAN_PATH
exec taskset -c 0,1 lean -j2 "${1:-Grid.lean}"
