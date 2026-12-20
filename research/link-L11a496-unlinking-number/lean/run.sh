#!/usr/bin/env bash
# Run from the task directory. No lake update or builds in FC.
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH="lean:$FC/.lake/build/lib/lean"
for package in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
lean --version
if (( $# )); then
  lean -j 3 "$@"
else
  lean -j 3 lean/Verify.lean
fi
