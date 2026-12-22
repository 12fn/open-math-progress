#!/bin/sh
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
version=$(cat "$FC/lean-toolchain")
export LEAN_PATH="$FC/.lake/packages/mathlib/.lake/build/lib/lean"
exec lean +"$version" -j1 -s65536 "$@"
