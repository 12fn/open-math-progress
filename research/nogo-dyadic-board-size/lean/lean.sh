#!/bin/sh
# Use prebuilt Mathlib without invoking lake or rebuilding the dependency tree.
set -eu
FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=
for dir in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$dir"
done
export LEAN_PATH
exec lean -j2 "$@"
