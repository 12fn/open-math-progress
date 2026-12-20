#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_PATH=.
for dep in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dep"
done
if [ "$#" -eq 0 ]; then set -- Main.lean; fi
exec systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 lean +"$(cat "$FC"/lean-toolchain)" -j3 -DwarningAsError=true "$@"
