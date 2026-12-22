#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
FC=${FC:-"$HOME/lean/formal-conjectures"}
export LEAN_PATH="$PWD"
for lib in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    export LEAN_PATH="$LEAN_PATH:$lib"
done
export LEAN_NUM_THREADS=1
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
"$lean" --version
for f in "${@:-Main}"; do
  "$lean" -j1 -DElab.async=false -o "$f.olean" "$f.lean"
done
