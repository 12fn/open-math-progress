#!/bin/sh
# Reruns all programs and the figure, one process at a time, and compares the output with the stored files.
# About 25 seconds on one core.  Needs Python 3.9 or later, standard library only.  No network.  PYTHON selects the Python program.
# With LOGS set to a directory, the output is written there and nothing is compared.
set -eu
unset PYTHONOPTIMIZE CDPATH
py=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
tmp=$(mktemp -d)
clean() { rm -f "$tmp/new" "$tmp/cycles.svg" "$tmp/cycles.tikz"; rmdir "$tmp"; }
trap clean EXIT
compare() {
    if [ -n "${LOGS:-}" ]; then cp "$tmp/new" "$LOGS/$1.log"; echo "$1: written"
    else diff "$root/check/logs/$1.log" "$tmp/new"; echo "$1: output matches"; fi
}
for name in krawczyk disc identities orbits; do
    nice "$py" -B "$root/check/$name.py" > "$tmp/new"
    compare "$name"
done
nice "$py" -B "$root/figure/figure.py" "$tmp" > "$tmp/new"
compare figure
cmp "$tmp/cycles.svg" "$root/figure/cycles.svg"
cmp "$tmp/cycles.tikz" "$root/figure/cycles.tikz"
echo "figure: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL CHECKS PASS"; fi
