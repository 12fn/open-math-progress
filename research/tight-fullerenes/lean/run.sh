#!/bin/bash
# Invoke from the workspace root. Only read the installed toolchain and libraries.
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export TMPDIR="$PWD"
build=$(mktemp -d lean/check.XXXXXXXX)
cleanup() {
    if [ -f "$build/Sphere.olean" ]; then unlink "$build/Sphere.olean"; fi
    rmdir "$build"
}
trap cleanup EXIT
export LEAN_PATH="$build:$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$p"
done
lean --version
lean -j2 -R lean -o "$build/Sphere.olean" lean/Sphere.lean
lean -j2 lean/Tight.lean
lean -j2 lean/Mutation.lean
