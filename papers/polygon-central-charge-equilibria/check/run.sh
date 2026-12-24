#!/bin/sh
# Reruns all checks, one process at a time, in a temporary copy, and compares the output with the stored files. Under a minute on one core.
# Needs Python 3.10 or later with NumPy, SymPy and mpmath. No network. PYTHON selects the Python program.
# With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset PYTHONOPTIMIZE    # it would switch off the assert statements
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
py=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
cp -R "$root/check" "$root/figure" "$tmp"
cd "$tmp"
for name in exact steps count thresholds; do
    nice "$py" -B "check/$name.py" > new.txt
    if [ -n "${LOGS:-}" ]; then
        cp new.txt "$LOGS/$name.log"
        echo "$name: written"
    else
        diff "$root/check/logs/$name.log" new.txt
        echo "$name: output matches"
    fi
done
rm figure/balance.svg figure/balance.tikz figure/profile.tikz    # so that an old copy cannot pass
nice "$py" -B figure/figure.py > new.txt
for name in balance.svg balance.tikz profile.tikz; do
    cmp "figure/$name" "$root/figure/$name"
done
echo "figures: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL CHECKS PASS"; fi
