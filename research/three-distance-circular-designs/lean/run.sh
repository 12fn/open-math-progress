#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean -j1 -M2000 -o Balance.olean Balance.lean
python3 make.py > regenerated.lean
cmp Examples.lean regenerated.lean
rm regenerated.lean
lean -j1 -M2000 -s65536 Examples.lean
