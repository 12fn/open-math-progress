#!/usr/bin/env bash
set -eu
: "${FC:?Set FC to the formal-conjectures checkout}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
export TMPDIR="$PWD/lean"
ulimit -c 0
ulimit -f 4800
[[ "$ELAN_TOOLCHAIN" == "leanprover/lean4:v4.33.1" ]]
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
export LEAN_PATH=lean
for dep in "$FC"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
compile() {
  echo "Checking $1"
  "$LEAN" -j2 -R lean -o "lean/$1.olean" "lean/$1.lean"
}
if [ "$#" -gt 0 ]; then
  for file in "$@"; do compile "$file"; done
else
  compile Criterion
  compile Cover
  for shape in Comb Fork Split; do
    for f in lean/"${shape}"Data*.lean lean/"${shape}"Tree*.lean; do
      compile "$(basename "$f" .lean)"
    done
    compile "$shape"
  done
  compile Model
  compile Order
  compile Result
  compile Finish
  compile Polynomial
  compile Mutation
fi
