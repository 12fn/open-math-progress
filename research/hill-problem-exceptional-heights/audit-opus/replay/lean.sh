#!/bin/bash
set -eu
export FC="${FC:-$HOME/lean/formal-conjectures}"
deps=("$FC"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH=$(IFS=:; echo "${deps[*]}")
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
lean --version
lean -j1 Factors.lean
