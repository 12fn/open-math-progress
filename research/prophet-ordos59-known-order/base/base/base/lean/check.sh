#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-~/lean/formal-conjectures}
paths=("$FC"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH=$(IFS=:; echo "${paths[*]}")
exec lean "+$(cat "$FC/lean-toolchain")" -j2 "${1:-Prophet.lean}"
