#!/bin/bash
# usage: FC=path/to/a/built/Mathlib/project bash check.sh
set -euo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
export LEAN_NUM_THREADS=2
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' "$D/Main.lean"; then echo "forbidden word"; exit 1; fi
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
cd "$FC"
lake env lean "$D/Main.lean" 2>&1 | tee "$log"
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$log")" = 5
if grep -qE 'error|sorryAx|warning' "$log"; then exit 1; fi
echo "LEAN OK"
