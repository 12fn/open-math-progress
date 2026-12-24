#!/bin/sh
# Reruns all checks and the figure in a temporary copy, one process at a time, and compares the output with the stored files.
# About a quarter of a minute on one core. Needs Python 3.10 or later, standard library only. No network. PYTHON selects the Python program.
# With LOGS set to a directory, the output is written there and nothing is compared.
set -eu
unset PYTHONOPTIMIZE    # it would switch off the assert statements
unset CDPATH            # with it, cd can print a path
py=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS"; LOGS=$(cd "$LOGS" && pwd); fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$root/check" "$root/figure" "$tmp"
cd "$tmp"
rm figure/regions.svg
run() {                 # run NAME SCRIPT [ARGUMENT]
    name=$1; shift
    nice "$py" -B "$@" > new.txt
    if [ -n "${LOGS:-}" ]; then
        cp new.txt "$LOGS/$name.log"
        echo "$name: written"
    else
        diff "$root/check/logs/$name.log" new.txt
        echo "$name: output matches"
    fi
}
run example check/example.py
run families check/families.py
run proof check/proof.py
run k3 check/k3.py
run groups check/groups.py
run groups-k5 check/groups.py k5
run figure figure/figure.py
cmp figure/regions.svg "$root/figure/regions.svg"
echo "figure: reproduced"
if [ -n "${LOGS:-}" ]; then echo "logs written, nothing compared"; else echo "ALL CHECKS PASS"; fi
