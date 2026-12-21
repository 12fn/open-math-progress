#!/usr/bin/env bash
# Optional search replay. Never overwrite the supplied certificates.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d ./.replay.XXXXXX)
cleanup() {
  for f in "$work"/*; do
    if [[ -f $f ]]; then unlink "$f"; fi
  done
  rmdir "$work"
}
trap cleanup EXIT
scope=(systemd-run --user --scope -q -p MemoryMax=6G)
"${scope[@]}" python3 -B generate.py > "$work/matching.txt"
"${scope[@]}" g++ -std=c++17 -O2 -Wall -Wextra -pedantic nested.cpp -o "$work/nested"
"${scope[@]}" "$work/nested" > "$work/nested.txt"
"${scope[@]}" python3 -B extra.py > "$work/extra.txt"
python3 -B check.py --directory "$work"
for name in matching nested extra; do
  if cmp -s "$work/$name.txt" "certs/$name.txt"; then
    echo "$name agrees byte for byte"
  else
    echo "$name produced different verified witnesses"
  fi
done
