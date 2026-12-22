#!/bin/bash
set -eu
export FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export LEAN_PATH="$PWD/lean"
for dep in "$FC"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"; done
lean -j1 -o lean/Tube.olean lean/Tube.lean
lean -j1 lean/Gaps.lean
