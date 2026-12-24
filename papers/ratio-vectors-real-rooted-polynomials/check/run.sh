#!/bin/sh
# Rerun all checks, one process at a time, in a temporary copy, and compare the output with the stored files. About half a minute on one core.
# Needs Python 3.10 or later with mpmath and sympy. No network. PYTHON selects the Python program.
# With LOGS set to a directory, the output is written there instead of being compared.
# The Lean files have their own script, lean/check.sh.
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
for name in five hand families; do
    nice "$py" -B "check/$name.py" > new.txt
    if [ -n "${LOGS:-}" ]; then
        mkdir -p "$LOGS"
        cp new.txt "$LOGS/$name.log"
        echo "$name: written"
    else
        diff "$root/check/logs/$name.log" new.txt
        echo "$name: output matches"
    fi
done
nice "$py" -B figure/figure.py > new.txt
cmp figure/sextics.svg "$root/figure/sextics.svg"
cmp figure/sextics.tikz "$root/figure/sextics.tikz"
echo "figure: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL CHECKS PASS"; fi
