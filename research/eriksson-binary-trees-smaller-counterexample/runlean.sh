#!/usr/bin/env bash
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export TMPDIR="$PWD/lean"
ulimit -c 0
ulimit -f 4800
[[ "$ELAN_TOOLCHAIN" == "leanprover/lean4:v4.33.1" ]]
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
export LEAN_PATH=lean
for dep in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
if [ "$#" -eq 0 ]; then set -- Tree Obstruction Result Fiber; fi
for file in "$@"; do
  echo "Checking $file"
  systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 "$LEAN" -j2 -R lean -o "lean/$file.olean" "lean/$file.lean"
done
