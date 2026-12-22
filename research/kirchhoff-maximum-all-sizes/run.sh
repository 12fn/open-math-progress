#!/bin/bash
# From this directory. No downloads. Keep build temporaries local.
set -euo pipefail
export TMPDIR="$PWD"
work=$(mktemp -d ./check.XXXXXX)
trap 'for file in "$work/bounds" "$work/recomputed.txt"; do if test -f "$file"; then unlink "$file"; fi; done; rmdir "$work"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all bounds.cpp -o "$work/bounds"
"$work/bounds" > "$work/recomputed.txt"
cmp "$work/recomputed.txt" bounds.txt
python3 -B check.py
