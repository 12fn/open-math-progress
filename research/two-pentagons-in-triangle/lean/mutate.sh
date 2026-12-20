#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
file="Corrupt$$"
trap 'rm "$file.lean"; if test -e "$file.olean"; then rm "$file.olean"; fi' EXIT
sed 's/⟨0,8,v2,v3,59⟩/⟨0,8,v2,v3,65⟩/' Rows.lean > "$file.lean"
if cmp -s Rows.lean "$file.lean"; then echo 'mutation not applied'; exit 1; fi
if output=$(./run.sh "$file.lean" 2>&1); then
  echo 'invalid row accepted'; exit 1
fi
printf '%s\n' "$output" | head -15
grep -q 'false' <<<"$output"
grep -q 'decide' <<<"$output"
echo 'Lean rejected the altered row.'
