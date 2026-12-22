#!/bin/sh
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
cmp "$FC/lean-toolchain" lean-toolchain
lean --version
export LEAN_PATH=.
export LEAN_NUM_THREADS=1
python3 generate.py | cmp Codes.lean -
lean -j1 -o Verify.olean Verify.lean
lean -j1 -o Codes.olean Codes.lean
lean -j1 Completion.lean
lean -j1 -o Parts.olean Parts.lean
lean -j1 Frames.lean
