#!/bin/bash
# FC must point to a formal-conjectures checkout with a built Mathlib.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/lean"
cp "$here"/{Kinase,Eigen,Result}.lean "$tmp/lean/"
cd "$tmp"
export LEAN_PATH=".:$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"
lean --version
out=""
for f in Kinase Eigen Result; do
  o=$(lean -j2 -o "lean/$f.olean" "lean/$f.lean" 2>&1) || { echo "$o"; echo "FAIL: Lean reports an error in $f.lean"; exit 1; }
  if [ -n "$o" ]; then echo "$o"; fi
  out="$out$o"
done
if echo "$out" | grep -q "sorry"; then echo "FAIL: sorry is used"; exit 1; fi
if ! echo "$out" | tr '\n' ' ' | grep -qE "'Kinase.highKinase' depends on axioms: \[propext, +Classical.choice, +Quot.sound\]"; then
  echo "FAIL: unexpected axiom list"; exit 1; fi
echo "PASS. The Lean files compile, with only the three standard axioms."
