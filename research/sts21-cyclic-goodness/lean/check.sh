#!/usr/bin/env bash
# Use the prebuilt Mathlib packages from FC read-only, without running Lake.
set -euo pipefail
cd "$(dirname "$0")"
: "${FC:?Set FC to the local formal-conjectures directory}"
export TMPDIR="$PWD" LEAN_NUM_THREADS=3
export LEAN_PATH=.
for package in "$FC"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
exec lean +leanprover/lean4:v4.33.1 -j3 -DwarningAsError=true "${1:-Main.lean}"
