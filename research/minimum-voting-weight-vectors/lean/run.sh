#!/bin/bash
set -eu
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)."
lean -j1 "${1:-Main.lean}"
