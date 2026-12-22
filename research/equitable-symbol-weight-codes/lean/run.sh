#!/bin/bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export LEAN_PATH=.
for i in "$FC"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$i"; done
exec lean +leanprover/lean4:v4.33.1 -j1 "$@"
