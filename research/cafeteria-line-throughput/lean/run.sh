#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export LEAN_PATH="$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)$FC/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1
if [ "$#" = 0 ]; then set -- Loads.lean Schedule.lean; fi
for file in "$@"; do
  lean -j1 "$file"
done
