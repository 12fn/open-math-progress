#!/bin/sh
# Run from lean/ with the specified FC checkout available.
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
cmp lean-toolchain "$FC/lean-toolchain"
lean -j1 -o NNI.olean NNI.lean
for pair in diameter second; do
    case "$pair" in
        diameter) file=Witness.lean ;;
        second) file=Second.lean ;;
    esac
    python3 generate.py "$pair" > regenerated.lean
    cmp "$file" regenerated.lean
    rm regenerated.lean
    LEAN_PATH=. lean -j1 "$file"
done
