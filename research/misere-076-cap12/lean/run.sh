#!/usr/bin/env bash
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
export LEAN_PATH="."
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
lean -j2 Result.lean
