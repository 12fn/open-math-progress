#!/bin/sh
# Rerun the checks for Theorems 1 and 2, one process at a time, in a temporary copy, and compare the output with the stored logs.
# A few seconds on one core. Needs Python 3.10 or later with NumPy (for prisms.py only). No network. PYTHON selects the Python program.
# With LOGS set to a directory, the output is written there instead of being compared.
# Theorem 7 has its own script, check/shapes.sh.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset PYTHONOPTIMIZE    # it would switch off the assert statements
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
py=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$root/check" "$root/figure" "$tmp"
cd "$tmp"
for name in exact second hand prisms figure; do
    file="check/$name.py"
    if [ "$name" = figure ]; then file=figure/figure.py; fi
    nice "$py" -B "$file" > new.txt
    if [ -n "${LOGS:-}" ]; then
        cp new.txt "$LOGS/$name.log"
        echo "$name: written"
    else
        diff "$root/check/logs/$name.log" new.txt
        echo "$name: output matches"
    fi
done
cmp figure/solids.svg "$root/figure/solids.svg"
cmp figure/solids.tikz "$root/figure/solids.tikz"
echo "figure: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, logs not compared"; else echo "ALL CHECKS PASS"; fi
