#!/bin/bash
set -eu
cd "$(dirname "$0")"
dir=$(mktemp -d ./negative.XXXXXXXX)
trap 'rm -f "$dir"/{Reject.lean,replay.log}; rmdir "$dir"' EXIT
# Keep definitions through the Example 5.2 literal, flip a corner and test the old peak.
sed -e '/^private theorem cell7_0/,$d' -e '0,/0b1110111/s//0b0110111/' Marks.lean > "$dir/Reject.lean"
cat >> "$dir/Reject.lean" <<'END'
example : peak m7 7 = 30 := by decide +kernel
end Marks
END
if lean -j1 "$dir/Reject.lean" > "$dir/replay.log" 2>&1; then
  echo 'corrupt mark accepted'
  exit 1
fi
cat "$dir/replay.log"
grep -qi 'is false' "$dir/replay.log"
echo 'Expected rejection verified'
