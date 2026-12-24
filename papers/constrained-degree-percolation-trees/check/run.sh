#!/bin/sh
# Rerun all checks, one process at a time, in a temporary copy, and compare the output with the stored files. About 20 seconds on one core.
# Needs Python 3.10 or later, no packages. No network. PYTHON selects the Python program.
# With LOGS set to a directory, the output is written there instead of being compared.
set -eu
unset PYTHONOPTIMIZE    # it would switch off the assert statements
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
py=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$root/check" "$root/figure" "$tmp"
cd "$tmp"
for name in short constants simulate critical; do
    nice "$py" -B "check/$name.py" > new.txt
    if [ -n "${LOGS:-}" ]; then
        cp new.txt "$LOGS/$name.log"
        echo "$name: written"
    else
        diff "$root/check/logs/$name.log" new.txt
        echo "$name: output matches"
    fi
done
nice "$py" -B figure/figure.py > new.txt
cmp figure/percolation.svg "$root/figure/percolation.svg"
cmp figure/percolation.tikz "$root/figure/percolation.tikz"
echo "figure: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL CHECKS PASS"; fi
