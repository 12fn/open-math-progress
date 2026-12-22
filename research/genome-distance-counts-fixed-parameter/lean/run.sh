#!/bin/sh
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
export PATH="$HOME/.elan/bin:$PATH"
test "$(cat "$FC/lean-toolchain")" = leanprover/lean4:v4.33.1
if [ "$#" != 0 ]; then exec sh base/base/lean/run.sh "$@"; fi
sh base/base/lean/run.sh lean/Projection.lean
sh base/base/lean/run.sh lean/Lift.lean
