#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-~/lean/formal-conjectures}
export LEAN_PATH=.
for d in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
export LEAN_NUM_THREADS=2
if [ "$#" -gt 0 ]; then
  lean -j2 "$@"
else
  lean -j2 -o CoreProof.olean CoreProof.lean
  lean -j2 Rows.lean
fi
