#!/usr/bin/env bash
set -uo pipefail
FC="$HOME/lean/formal-conjectures"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
SRC=./lean
A=./audit-opus
build=$A/build; mkdir -p $build
# copy sources so we can append #print axioms ourselves
mkdir -p $A/src; cp $SRC/*.lean $A/src/
cat >> $A/src/All.lean <<'EOP'

#print axioms Sharp.arbitrary_line
#print axioms Sharp.open_sharpness
EOP
export LEAN_PATH="$build"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$lib"; done
lean --version
for unit in Axis Line Weights Cubic Rolle Escape Neighborhood Implicit Force Branch Uniform Sharpness All; do
  echo "== $unit $(date +%T)"
  lean -j 3 -R $A/src -o "$build/$unit.olean" "$A/src/$unit.lean" 2>&1
  echo "exit $?"
done
echo DONE $(date +%T)
