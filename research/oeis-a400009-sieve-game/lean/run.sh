#!/usr/bin/env bash
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
paths=()
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do paths+=("$lib"); done
export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
exec lean -j2 "$@"
