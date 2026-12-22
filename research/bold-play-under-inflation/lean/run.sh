#!/bin/bash
set -eu
cd "$(dirname "$0")"
export FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"$FC/.lake/build/lib/lean"
export LEAN_NUM_THREADS=2
exec lean -j2 -M2350 "${@:-Bold.lean}"
