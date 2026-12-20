#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-~/lean/formal-conjectures}
export LEAN_PATH=.
for dir in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dir"
done
export LEAN_NUM_THREADS=2
for file in "$@"; do
  lean +v4.33.1 -j2 -o "${file%.lean}.olean" "$file"
done
