#!/bin/bash
set -euo pipefail
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_NUM_THREADS=1
toolchain=$(cat "$FC/lean-toolchain")
test "$toolchain" = leanprover/lean4:v4.33.1
python3 lean/generate.py
lean +"$toolchain" -j1 lean/Main.lean |tee lean/build.log
test "$(grep -Fc 'depends on axioms: [propext]' lean/build.log)" = 2
# Alter a switch without changing any definitions or inputs.
sed 's/alt w370_6 12/alt w370_6 11/g' lean/Main.lean >lean/Corrupt.lean
if lean +"$toolchain" -j1 lean/Corrupt.lean >lean/rejection.log 2>&1;then
    echo 'mutation unexpectedly accepted'
    exit 1
fi
grep -E 'false|decide' lean/rejection.log |head -4
sed -i "/depends on axioms/d" lean/rejection.log
rm lean/Corrupt.lean
