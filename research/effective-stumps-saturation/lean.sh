#!/bin/bash
set -eu
FC=${FC:-"$HOME/lean/formal-conjectures"}
leanbin="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
export LEAN_PATH=""
for pkg in "$FC"/.lake/packages/*; do
  if test -d "$pkg/.lake/build/lib/lean"; then
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$pkg/.lake/build/lib/lean"
  fi
done
export TMPDIR="$PWD"
exec systemd-run --user --scope -q -p MemoryMax=8G "$leanbin" -j2 "${1:-Chains.lean}"
