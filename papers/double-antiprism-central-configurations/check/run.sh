#!/bin/sh
# Runs all checks, one process at a time, in a temporary copy, and compares each output with the stored log. It stops at the first failure.
# About 30 seconds on one core. Needs Python 3.9 or later with NumPy. No network. PYTHON selects the Python program.
# With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
py=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$root/check" "$root/figure" "$tmp"
cd "$tmp"
for name in steps forces table example; do
    nice "$py" -B "check/$name.py" > new.txt
    if [ -n "${LOGS:-}" ]; then
        cp new.txt "$LOGS/$name.log"
        echo "$name: written"
    else
        diff "$root/check/logs/$name.log" new.txt
        echo "$name: output matches"
    fi
done
rm figure/antiprism.svg figure/antiprism.tikz
nice "$py" -B figure/figure.py > new.txt
cmp figure/antiprism.svg "$root/figure/antiprism.svg"
cmp figure/antiprism.tikz "$root/figure/antiprism.tikz"
echo "figures: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, logs not compared"; else echo "ALL CHECKS PASS"; fi
