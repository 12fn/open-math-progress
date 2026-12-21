#!/bin/bash
set -euo pipefail
: "${FC:=$HOME/lean/formal-conjectures}"
export TMPDIR="$PWD" LEAN_NUM_THREADS=3 LEAN_PATH=.
for package in "$FC"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
exec lean +leanprover/lean4:v4.33.1 -j3 -DwarningAsError=true "${1:-lean/Exact.lean}"
