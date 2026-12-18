#!/bin/bash
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
# usage: ./mk.sh Cup/Defs.lean [more files...]   kernel-checks each file and writes build/<file>.olean
# (uses the existing Mathlib checkout read-only; nothing is built there)
FC=${FC}
HERE="$(cd "$(dirname "$0")" && pwd)"
for f in "$@"; do
  o="build/${f%.lean}.olean"; mkdir -p "$HERE/$(dirname "$o")"
  echo "== $f"
  (cd "$FC" && PATH=$HOME/.elan/bin:$PATH nice lake env bash -c "LEAN_PATH=$HERE/build:\$LEAN_PATH lean --root=$HERE $HERE/$f -o $HERE/$o") || { echo "FAILED: $f"; exit 1; }
done
