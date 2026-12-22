#!/bin/bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_NUM_THREADS=1
if [ "$#" -eq 0 ]; then
  lean -j1 Jet.lean
  lean -j1 Spectrum.lean
else
  lean -j1 "$@"
fi
