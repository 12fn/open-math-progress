#!/bin/sh
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
version=$(cat "$FC/lean-toolchain")
export LEAN_PATH=
for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$d"
done
exec lean +"$version" -j1 -s32768 "$@"
