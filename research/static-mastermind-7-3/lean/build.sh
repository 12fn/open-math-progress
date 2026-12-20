#!/bin/bash
# From task root run ./scope bash lean/build.sh
set -eu
cd lean
export FC="${FC:-$HOME/lean/formal-conjectures}"
cmp lean-toolchain "$FC/lean-toolchain"
export LEAN_PATH=.
export LEAN_NUM_THREADS=1
ulimit -s 65536
lean -o Verify.olean Verify.lean
python3 generate.py
build_piece() {
  echo "Checking $1"
  lean -j1 -s65536 -o "${1%.lean}.olean" "$1" || exit 255
}
export -f build_piece
printf '%s\n' Generated/Part*.lean | xargs -n1 -P3 bash -c 'build_piece "$1"' _
build_piece Generated/All.lean
build_piece Lower.lean
build_piece Witness.lean
build_piece Game.lean
python3 upper.py
build_piece Upper.lean
build_piece Main.lean
build_piece Negative.lean
