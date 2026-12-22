#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
skip() { echo "SKIP Lean ($1)"; exit 0; }
command -v lean >/dev/null || skip "lean missing from PATH"
FC=${FC:-"$HOME/lean/formal-conjectures"}
[[ -r "$FC/lean-toolchain" && -r "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean" ]] || skip "set FC to a built formal-conjectures project with Mathlib"
FC=$(cd "$FC" && pwd)
toolchain=$(cat "$FC/lean-toolchain")
compiler=$(command -v lean)
if command -v elan >/dev/null && [[ "$compiler" -ef "$(command -v elan)" ]]; then
    name=${toolchain//\//--}
    compiler="${ELAN_HOME:-$HOME/.elan}/toolchains/${name//:/---}/bin/lean"
    [[ -x "$compiler" ]] || skip "local toolchain $toolchain missing"
fi
work=$(mktemp -d)
trap 'find "$work" -maxdepth 1 -type f -delete && rmdir "$work"' EXIT
cp ./*.lean "$work/"
export LEAN_PATH=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)"$FC/.lake/build/lib/lean:."
cd "$work"
"$compiler" --version
for file in Region Bounds Addition Step; do
    "$compiler" -j2 -M3000 -o "$file.olean" "$file.lean"
done
report=$("$compiler" -j2 -M3000 Criterion.lean) || { echo "$report"; exit 1; }
echo "$report"
grep -Fq "'Global.criterion' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report"
