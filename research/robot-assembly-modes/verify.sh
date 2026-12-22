#!/bin/bash
# Python 3.10+, standard library only. Compares each run with its saved output.
set -eu
cd "$(dirname "$0")"
run() {
    echo "== $1"
    out="$(python3 -B "$1")"
    echo "$out"
    if [ "$out" != "$(cat "$2")" ]; then
        echo "DIFFERENT from $2" >&2
        exit 1
    fi
}
run verify.py checks.txt
run verify_symmetric.py symmetric-checks.txt
run real_examples.py real-checks.txt
run coincident_pins.py coincident-pins.txt
echo "ALL CHECKS PASSED"
