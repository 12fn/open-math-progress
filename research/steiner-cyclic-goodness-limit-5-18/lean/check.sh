#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${FC:=$HOME/lean/formal-conjectures}"
export TMPDIR="$PWD" LEAN_NUM_THREADS=3 LEAN_PATH=.
for package in "$FC"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
if [[ $# -eq 0 ]]; then set -- Main.lean; fi
exec lean +leanprover/lean4:v4.33.1 -j3 -DwarningAsError=true "$@"
