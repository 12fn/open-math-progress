#!/bin/bash
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH=lean
for dir in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"
done
exec taskset -c 0-3 lean -j 3 "$@"
