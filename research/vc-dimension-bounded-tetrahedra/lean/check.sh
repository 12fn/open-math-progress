#!/bin/bash
# From the project root. Writes intermediate oleans only in lean/.
set -euo pipefail
export FC=${FC:-$HOME/lean/formal-conjectures}
python3 lean/generate.py | cmp - lean/Certificate.lean
lean/leanc --version
for m in Defs Geometry Perturb Templates Certificate; do
    echo "Checking $m"
    lean/leanc -o "$m.olean" "$m.lean"
done
out=$(lean/leanc Result.lean)
printf '%s\n' "$out"
for name in sixteen fifteen; do
    grep -Fxq "'Tetra.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$out"
done
# Change an inside/outside bit in the first verified row. Do not touch the proof.
tmp=$(mktemp lean/MutationXXXXXXXX.lean)
trap 'rm -f "$tmp"' EXIT
sed -e '/def row0 /s/(0, false)/(0, true)/' -e '/theorem ok0 /q' lean/Certificate.lean > "$tmp"
echo 'end Tetra' >> "$tmp"
if msg=$(lean/leanc "${tmp#lean/}" 2>&1); then
    echo 'Corrupted template accepted' >&2
    exit 1
fi
printf '%s\n' "$msg" | head -c 500
grep -qi 'false' <<<"$msg"
echo 'Lean rejected the mutated template.'
