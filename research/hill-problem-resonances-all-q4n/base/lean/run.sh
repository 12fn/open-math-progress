#!/bin/bash
set -eu
: "${FC:=$HOME/lean/formal-conjectures}"
deps=("$FC"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH=$(IFS=:; echo "${deps[*]}")
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
exec lean -j2 "${1:-lean/Branch.lean}"
