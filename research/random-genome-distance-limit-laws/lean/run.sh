#!/bin/sh
# Called from the project directory. Compile the three files in memory.
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
test "$(cat "$FC/lean-toolchain")" = leanprover/lean4:v4.33.1
set -- lean/Swaps.lean lean/Prices.lean lean/Cutoff.lean
for f do test -s "$f"; done
cat "$@" | sh base/base/lean/run.sh --stdin
