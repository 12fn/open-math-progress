#!/bin/bash
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"
exec lean -j2 "$@"
