#!/usr/bin/env bash
# Run from any directory. By default rebuild every Lean proof from source.
set -euo pipefail
cd "$(dirname "$0")"
FC="${FC:-$HOME/lean/formal-conjectures}"
cmp lean-toolchain "$FC/lean-toolchain"
export LEAN_PATH="$PWD"
export TMPDIR="$PWD"
lean --version
case "${1:-all}" in
  core) modules=(Verify Geometry G1_2 G2_4) ;;
  all) modules=(Verify Geometry G1_2 G2_4 G1_4 G2_6 G1_5 G2_7 G3_6 Result
                G1_6 Chunks Packed Portions G2_10 Infinite) ;;
  *) echo 'Use core or all' >&2; exit 2 ;;
esac
for mod in "${modules[@]}"; do
  echo "Checking $mod"
  lean -j1 -s65536 -M8700 -o "$mod.olean" "$mod.lean"
done
if [[ "${1:-all}" == core ]]; then
  lean -j1 Core.lean
fi
python3 mutation.py
