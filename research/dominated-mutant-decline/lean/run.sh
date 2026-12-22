#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=""
for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$d"
done
if [ "$#" -eq 0 ]; then set -- Dominated.lean; fi
exec lean -j1 "$@"
