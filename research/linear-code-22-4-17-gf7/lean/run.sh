#!/bin/bash
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export LEAN_PATH="$PWD/build:$PWD/lean"
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$p"
done
lean -j1 -M 6000 "$@"
