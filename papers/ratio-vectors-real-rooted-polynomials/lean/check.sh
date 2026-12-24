#!/bin/sh
# usage: FC=/path/to/project ./check.sh
# Compiles RatioFive.lean and RatioSix.lean (about 15 seconds) and compares everything Lean prints with axioms-five.txt and axioms-six.txt.
# So any error, any warning (also the one for sorry) and any axiom besides the three standard ones makes it fail.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
for n in Five Six; do
    f=Ratio$n.lean; want=axioms-$(echo "$n" | tr FS fs).txt
    if grep -nwE 'sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|debug' "$f"; then
        echo "FAILED: forbidden word in $f" >&2; exit 1
    fi
    if ! ./lean.sh "$f" > "$tmp" 2>&1; then
        cat "$tmp"; echo "FAILED: $f does not compile" >&2; exit 1
    fi
    diff "$want" "$tmp"
    cat "$want"
done
echo "LEAN CHECK PASSED"
