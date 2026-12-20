#!/usr/bin/env bash
# Run from the workspace root. Read the installed toolchain and oleans in place.
set -euo pipefail
: "${FC:?Set FC to the formal-conjectures directory}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d $lib ]]; then
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"
  fi
done
lean --version
lean -j2 "${1:-lean/Q4.lean}"
