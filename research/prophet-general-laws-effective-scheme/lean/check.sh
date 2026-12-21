#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
FC=${FC:-$HOME/lean/formal-conjectures}
paths=("$FC"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH=$(IFS=:; echo "${paths[*]}")
export PATH="$HOME/.elan/bin:$PATH"
export TMPDIR="$PWD"
version=$(cat "$FC/lean-toolchain")
if (( $# == 0 )); then set -- *.lean; fi
for file in "$@"; do
    lean "+$version" -j2 "$file"
done
