#!/bin/sh
# usage: FC=/path/to/project ./check.sh
# Compiles ZeroDiagonalSpread.lean (about ten seconds) and compares everything Lean prints with axioms.txt.
# So any error, any warning (also the one for sorry) and any axiom besides the three standard ones makes it fail.
set -eu
cd "$(dirname "$0")"
f=ZeroDiagonalSpread.lean
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
if grep -nwE 'sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|debug' "$f"; then
    echo "FAILED: forbidden word in $f" >&2; exit 1
fi
if ! ./lean.sh "$f" > "$tmp" 2>&1; then
    cat "$tmp"; echo "FAILED: $f does not compile" >&2; exit 1
fi
diff axioms.txt "$tmp" || { echo "FAILED: the output of Lean differs from axioms.txt" >&2; exit 1; }
cat axioms.txt
echo "LEAN CHECK PASSED"
