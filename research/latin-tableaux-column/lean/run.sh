#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH="$PWD"
for pkg in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
export TMPDIR="$PWD"
exec lean -j 3 "$@"
