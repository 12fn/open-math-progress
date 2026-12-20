#!/bin/bash
set -eu
for name in "$@"; do
  echo "Checking $name"
  systemd-run --user --scope -q -p MemoryMax=6G lean/run.sh -o "lean/$name.olean" "lean/$name.lean"
  test "$(stat -c%s "lean/$name.olean")" -lt 5000000
done
