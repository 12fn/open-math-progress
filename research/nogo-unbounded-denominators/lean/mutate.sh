#!/bin/sh
set -eu
FC=${FC:-"$HOME/lean/formal-conjectures"}
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
# Re-run the independent small computation on a false comparison (7/8).
if out=$(sed -e 's/\.chain 4/.chain 3/g' -e '/^end NoGo/,$d' lean/NoGo.lean | lean -j2 --stdin 2>&1)
then
    echo "accepted wrong value"
    exit 1
fi
printf '%s\n' "$out" | head -12
printf '%s\n' "$out" | grep -qx 'is false'
echo 'rejected false 7/8 comparison as expected'
