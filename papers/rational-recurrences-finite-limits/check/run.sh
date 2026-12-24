#!/bin/sh
# Reruns all checks and the figure in a temporary copy, one process at a time, and compares the output with the stored files.
# About 15 seconds on one core. Needs Python 3.10 or later, standard library only. No network. PYTHON selects the Python program.
# With LOGS set to a directory, the output is written there and nothing is compared.
# The Lean file has its own script, lean/check.sh.
set -eu
unset PYTHONOPTIMIZE    # it would switch off the assert statements
py=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$root/check" "$root/figure" "$tmp"
cd "$tmp"
rm figure/orbits.svg figure/orbits.tikz
for name in identities star orbits; do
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
cmp figure/orbits.svg "$root/figure/orbits.svg"
cmp figure/orbits.tikz "$root/figure/orbits.tikz"
echo "figure: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL CHECKS PASS"; fi
