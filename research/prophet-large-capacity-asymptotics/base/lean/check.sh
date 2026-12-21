#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
paths=("$FC"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH=$(IFS=:; echo "${paths[*]}")
export PATH="$HOME/.elan/bin:$PATH"
export TMPDIR="$PWD"
exec lean "+$(cat "$FC/lean-toolchain")" -j2 "${1:-Diagonal.lean}"
