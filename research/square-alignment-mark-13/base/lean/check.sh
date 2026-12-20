#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
cmp lean-toolchain "$FC/lean-toolchain"
lean --version
lean -j1 -s 32768 Marks.lean
