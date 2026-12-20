#!/usr/bin/env bash
# Run after check.sh. Change the value in the claim but preserve the proof.
set -euo pipefail
cd "$(dirname "$0")"
./run.sh --stdin < Main.lean >/dev/null
if out=$(sed 's/IsGreatest sums (18-/IsGreatest sums (19-/' Main.lean |
         ./run.sh --stdin 2>&1); then
    echo 'Unexpectedly accepted a false optimum' >&2
    exit 1
fi
grep -qi 'type mismatch' <<< "$out" && grep -q '19 - 10' <<< "$out" || {
    echo "$out" >&2
    exit 1
}
echo 'PASS Lean rejected the altered optimum'
