#!/usr/bin/env bash
# Offline, reads existing oleans directly. Do not invoke lake or elan.
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
leanbin=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"}
packages=${LEAN_PKGS:-"$HOME/lean/formal-conjectures/.lake/packages"}
paths=("$packages"/*/.lake/build/lib/lean)
export LEAN_PATH=$(IFS=:; echo "${paths[*]}")
"$leanbin" --version
sha256sum ../lean/MomentBound.lean
/usr/bin/time -f 'peak RSS %M KiB, elapsed %e s, status %x' "$leanbin" -j2 -M 6200 ../lean/MomentBound.lean
