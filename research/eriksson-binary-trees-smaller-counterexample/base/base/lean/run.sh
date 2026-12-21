#!/usr/bin/env bash
set -eu
: "${FC:?Set FC to the formal-conjectures checkout}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export LEAN_PATH=lean
for dep in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
compile() {
  lean -j2 -R lean -o "lean/$1.olean" "lean/$1.lean"
}
if [ "$#" -gt 0 ]; then
  for file in "$@"; do compile "$file"; done
else
  compile Criterion
  compile Cover
  compile Seven
  compile Model
  compile Order
  compile Result
  compile Mutation
fi
