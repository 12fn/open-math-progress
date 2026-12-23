#!/usr/bin/env bash
# Compiles every Lean file of this folder in a temporary folder and prints the axioms of the main theorems.
# Needs a checkout of formal-conjectures with a built Mathlib in $FC. Set LEAN to use a particular lean binary.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
FC=${FC:-$HOME/lean/formal-conjectures}
want=$(cat "$here/lean-toolchain")
if [ -z "${LEAN:-}" ]; then
  LEAN=$HOME/.elan/toolchains/$(printf %s "$want" | sed 's,/,--,; s,:,---,')/bin/lean
fi
[ -x "$LEAN" ] || { echo "no Lean for $want at $LEAN"; exit 3; }
[ -d "$FC/.lake/packages/mathlib/.lake/build/lib/lean" ] || { echo "no built Mathlib in $FC"; exit 3; }
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$here"/*.lean "$work/"
mkdir "$work/Cert2"
cp "$here"/Cert2/*.lean "$work/Cert2/"
cd "$work"
path=.
for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do path=$path:$d; done
export LEAN_PATH=$path
compile() { echo "== $1"; "$LEAN" -j2 -o "$1.olean" "$1.lean"; }
for m in Bound Coefficients Refinement Scalar2; do compile "$m"; done
echo "== Cert2/P0 to Cert2/P15, ${JOBS:-3} at a time"
seq 0 15 | xargs -P "${JOBS:-3}" -I{} "$LEAN" -j1 -DElab.async=false -o Cert2/P{}.olean Cert2/P{}.lean
for m in Cert2 Weighted2 Prefix MatrixBound Ultra; do compile "$m"; done
echo "all Lean files compiled"
