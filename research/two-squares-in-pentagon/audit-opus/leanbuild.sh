#!/bin/bash
# Independent rebuild of ../lean/*.lean into ./leanbuild (1 core).
set -eu
export PATH=$HOME/.elan/bin:$PATH
FC=$HOME/lean/formal-conjectures
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH=leanbuild
for dir in "$FC"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"; done
for m in Constants Bounds Model Dual Symmetry Upper Plane Pentagon Optimum; do
  echo "== $m"
  taskset -c 3 lean -j 1 -o leanbuild/$m.olean leanbuild/$m.lean
done
echo BUILD_DONE
