#!/usr/bin/env bash
# Run after lean/check.sh. Compile a temporary copy with one corrupted Walsh coefficient.
set -eu
bad=lean/CorruptedWalsh.lean
test ! -e "$bad"
trap 'rm "$bad"' EXIT
sed 's/table 22 = \[10,/table 22 = [11,/' lean/Walsh.lean > "$bad"
if out=$(lean/run.sh "$bad" 2>&1); then
    echo "Corrupted table accepted" >&2
    exit 1
fi
echo "$out"
grep -q 'decide' <<< "$out"
grep -q 'false' <<< "$out"
echo 'Lean rejected the corrupted row 22'
