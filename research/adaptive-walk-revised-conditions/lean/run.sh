#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_PATH="$PWD"
for p in "$FC"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
export LEAN_NUM_THREADS=1
exec lean +leanprover/lean4:v4.33.1 -j1 "$@"
