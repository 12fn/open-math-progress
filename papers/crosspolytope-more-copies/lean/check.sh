#!/bin/sh
# usage: FC=/path/to/project ./check.sh
# Compiles MoreCopies.lean (about 6 minutes, 6.5 GB of memory) and compares everything Lean prints with axioms.txt.
# So any error, any warning (also the one for sorry) and any axiom besides the three standard ones makes it fail.
set -eu
cd "$(dirname "$0")"
f=MoreCopies.lean
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
# one line of the introduction says that native_decide and bv_decide are not used
if grep -nwE 'sorry|admit|native_decide|bv_decide|axiom|implemented_by|extern|unsafe|debug' "$f" |
    grep -vxF '45:Everything is checked by the kernel (`decide +kernel`): no `native_decide`, no `bv_decide`.'; then
    echo "FAILED: forbidden word in $f" >&2; exit 1
fi
if ! ./lean.sh "$f" > "$tmp" 2>&1; then
    cat "$tmp"; echo "FAILED: $f does not compile" >&2; exit 1
fi
diff axioms.txt "$tmp"
cat axioms.txt
echo "LEAN CHECK PASSED"
