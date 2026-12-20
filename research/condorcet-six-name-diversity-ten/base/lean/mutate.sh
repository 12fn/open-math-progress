#!/usr/bin/env bash
# Lower.olean is built by check.sh. Repeat an index among the 45 selected views.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d "$PWD/mutationXXXXXX")
trap 'rm -f "$tmp"/Bad.lean "$tmp"/log; rmdir "$tmp"' EXIT
sed -e 's/\[\[19, 18,/[[18, 18,/' -e '/^theorem witness6/,$d' Case6.lean > "$tmp/Bad.lean"
echo 'end Diversity' >> "$tmp/Bad.lean"
if ./run -s 65536 "$tmp/Bad.lean" > "$tmp/log" 2>&1; then
  echo "unexpectedly accepted"; exit 1
fi
cat "$tmp/log"
grep -q 'allSix 45' "$tmp/log"
grep -qi 'false' "$tmp/log"
echo "PASS kernel mutation"
