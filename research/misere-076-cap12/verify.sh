#!/usr/bin/env bash
# Run from the project root. Keep the compilation and regeneration local.
set -euo pipefail
scope=(systemd-run --user --scope -q -p MemoryMax=6G)
temp=$(mktemp -d ./verify.XXXXXXXX)
cleanup_verification_files() {
  for file in check_small small.txt strategy.txt; do
    if [[ -f "$temp/$file" ]]; then rm "$temp/$file"; fi
  done
  rmdir "$temp"
}
trap cleanup_verification_files EXIT
"${scope[@]}" python3 search.py "$temp"
cmp "$temp/small.txt" certificates/small.txt
cmp "$temp/strategy.txt" certificates/strategy.txt
echo 'Certificates regenerated identically'
TMPDIR="$temp" g++ -std=c++17 -O3 -Wall -Wextra -pedantic check_small.cpp -o "$temp/check_small"
"${scope[@]}" python3 mutate.py "$temp/check_small"
(
  cd lean
  "${scope[@]}" bash run.sh
)
