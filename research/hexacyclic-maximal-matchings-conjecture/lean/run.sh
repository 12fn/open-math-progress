#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
export LEAN_PATH=.
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
if [ $# = 0 ]; then
  lean -j2 -M 7800 Five.lean
  set -- Tables.lean
fi
exec lean -j2 -M 7800 "$@"
