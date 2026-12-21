#!/bin/bash
set -eu
export PATH="$HOME/.elan/bin:$PATH"
FC="$HOME/lean/formal-conjectures"
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
cd "$(dirname "$0")/lb"
export LEAN_PATH=".:$FC/.lake/build/lib/lean"
for pkg in "$FC"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"; done
lean --version
for n in Basic Prices Jobs Fill Tail Extend Ratio Effective Fluid Attain; do
  echo "== $n"; lean -j 3 -o "$n.olean" "$n.lean"
done
