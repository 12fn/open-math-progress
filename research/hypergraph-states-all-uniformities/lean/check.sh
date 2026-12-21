#!/usr/bin/env bash
# Run from the project root. Keep created module files in a fresh local directory.
set -euo pipefail
export FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH
LEAN_PATH=$(mktemp -d lean/build.XXXXXX)
build=$LEAN_PATH
trap 'rm -f "$build"/*.olean "$build"/*.olean.* "$build"/*.ir; rmdir "$build"' EXIT
for package in "$FC"/.lake/packages/*; do
    LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
lean --version
for module in Taylor Peak Rays Leading Local; do
    echo "Checking $module"
    lean -j2 -o "$build/$module.olean" "lean/$module.lean"
done
lean -j2 lean/Audit.lean
