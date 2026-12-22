#!/usr/bin/env bash
# Runs lean with the libraries of a built formal-conjectures checkout (variable FC).
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=""
for dep in "$FC"/.lake/packages/* "$FC"; do
  export LEAN_PATH="$dep/.lake/build/lib/lean:$LEAN_PATH"
done
type -P lean >/dev/null || { echo "lean not found on PATH" >&2; exit 1; }
exec lean -j1 "$@"
