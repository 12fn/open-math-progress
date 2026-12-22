#!/bin/bash
set -eu
cd "$(dirname "$0")"
bash run.sh
tmp=$(mktemp --suffix=.lean GridMutantXXXXXXXX)
trap 'rm "$tmp"' EXIT
sed '/^#print/d; s/67274331104623532042/67274331104623532043/' Grid.lean > "$tmp"
if out=$(bash run.sh "$tmp" 2>&1); then
  echo 'unexpectedly accepted a wrong OEIS entry' >&2
  exit 1
fi
printf '%s\n' "$out" | head -c 1100
grep -F "is false" <<< "$out" >/dev/null
