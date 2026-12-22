#!/bin/bash
set -eu
FC=${FC:-$HOME/lean/formal-conjectures}
export LEAN_PATH=lean
for d in "$FC"/.lake/packages/*/.lake/build/lib/lean "$FC"/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$d"
done
export LEAN_NUM_THREADS=1
leanbin="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
"$leanbin" -j1 -M2100 "$@"
