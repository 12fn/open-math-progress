#!/usr/bin/env bash
# Run in lean/ after check.sh. Keep the good modules untouched.
set -euo pipefail
source env.sh
tmp=$(mktemp -d ./negative.XXXXXXXX)
trap 'rm -f "$tmp"/{Data.lean,Data.olean,Planes.olean,Verify.lean,boxes.hex}; rmdir "$tmp"' EXIT
cp Planes.olean Verify.lean "$tmp/"
(
cd "$tmp"
# A valid but incorrect box on just one row.
sed '2s/.*/3f01013f013f013f/' ../../cert/boxes.hex > boxes.hex
python3 ../transpose.py boxes.hex
lean -j2 -o Data.olean Data.lean
if result=$(lean -j2 Verify.lean 2>&1); then
    echo "ERROR: mutated truth table was accepted"
    exit 1
fi
printf '%s\n' "${result:0:1000}"
[[ "$result" == *"(kernel)"* && "$result" == *"decide"* && "$result" == *"traceCol"* ]]
echo "PASS: kernel rejected the modified table"
)
