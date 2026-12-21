#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
mkdir -p .build
./run --version
for unit in Response Closure Matching Pauling Index Finite Certificates; do
    ./run -o ".build/$unit.olean" "$unit.lean"
done
# Require an actual negative decision, as distinct from e.g. a timeout.
testfile=".build/Negative.lean"
cat > "$testfile" <<'LEAN'
import Certificates
open Four Four.linear
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
example : checkInverse edges 5 10561 B = true := by decide +kernel
LEAN
if ./run "$testfile" > .build/negative.log 2>&1; then
    echo 'corrupted Lean witness accepted'
    exit 1
fi
grep -Eq 'is false|reduced to.*false|evaluated to.*false' .build/negative.log || {
    cat .build/negative.log
    exit 1
}
echo 'Lean rejected a corrupted inverse scale'
rm "$testfile"
