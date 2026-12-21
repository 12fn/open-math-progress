#!/usr/bin/env bash
set -eu
export FC=${FC:-$HOME/lean/formal-conjectures}
export LEAN_PATH=lean
for package in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
exec systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 lean -j 3 -R lean "$@"
