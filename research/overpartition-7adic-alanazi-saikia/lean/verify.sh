#!/bin/bash
# Compile from source into an isolated temporary directory here.
set -euo pipefail
cd "$(dirname "$0")"
export FC=${FC:-"$HOME/lean/formal-conjectures"}
cmp lean-toolchain "$FC/lean-toolchain"
build=$(mktemp -d "$PWD/.verify.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
cp Tower.lean Bounds.lean Witness.lean "$build"
cd "$build"
export TMPDIR="$PWD"
export LEAN_PATH="$PWD"
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    export LEAN_PATH="$LEAN_PATH:$p"
done
ulimit -v 11534336
ulimit -c 0
lean_command=(lean -j 1)
"${lean_command[@]}" --version
"${lean_command[@]}" -o Tower.olean Tower.lean
"${lean_command[@]}" -o Bounds.olean Bounds.lean
"${lean_command[@]}" Witness.lean
# A change by seven preserves the elementary divisibility at block 0.
# It must still be detected by the polynomial check.
sed -i 's/-42,-10458/-35,-10458/' Tower.lean
grep -q -- '-35,-10458' Tower.lean
"${lean_command[@]}" -o Tower.olean Tower.lean >mutation-build.log
"${lean_command[@]}" -o Bounds.olean Bounds.lean >>mutation-build.log
if "${lean_command[@]}" Witness.lean >mutation.log 2>&1; then
    echo 'Mutated witness accepted' >&2
    exit 1
fi
line=$(grep -n '^theorem packed ' Witness.lean | cut -d: -f1)
grep "^Witness.lean:$line:.*error:" mutation.log
grep -q 'false' mutation.log || { head -c 900 mutation.log; exit 1; }
echo 'PASS. The kernel rejected the corrupted comparison.'
