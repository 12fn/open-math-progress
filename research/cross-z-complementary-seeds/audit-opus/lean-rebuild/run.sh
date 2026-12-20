#!/bin/bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH="$PWD"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$lib"; done
exec lean -j2 "$@"
