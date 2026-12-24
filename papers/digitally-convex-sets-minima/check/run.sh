#!/bin/sh
# Rerun every check, one process at a time, in a temporary copy. A few minutes on one core.
# Needs Python 3.10 or later and a C++20 compiler. No packages, no network.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -I -B check.py > new.log
diff checks.log new.log
echo "check.py: output matches checks.log"
cd referee
g++ -O2 -std=c++20 ref.cpp -o ref
{
    for job in "table" "arms 5 14" "kempe 6" "ktree 1 14" "ktree 2 12" "ktree 3 11" \
               "ktree 4 11" "ktree 5 11" "block 12 11" "local 10" "text 12"; do
        echo "## $job"
        # shellcheck disable=SC2086
        nice ./ref $job
    done
} > new.log
if grep -E "BAD|MISMATCH|NONEDGE|BLOCKCOUNT|bad=[1-9]" new.log; then exit 1; fi
diff ref.log new.log
echo "ref.cpp: output matches ref.log"
echo "ALL CHECKS PASS"
