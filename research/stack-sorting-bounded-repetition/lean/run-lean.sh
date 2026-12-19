#!/bin/bash
set -eu
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}"
export TMPDIR="$PWD"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_NUM_THREADS=3
export LEAN_PATH="$PWD:$FC/.lake/build/lib/lean"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
exec taskset -c 0-3 lean -j3 "$@"
