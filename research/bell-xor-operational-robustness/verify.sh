#!/bin/sh
set -eu
# One memory and affinity scope shared by all three processes. No bytecode.
exec sh base/base/run.sh sh -eu -c '
    (cd base && python -B verify.py) & first=$!
    (cd base && python -B walsh.py) & second=$!
    python -B check_rates.py & third=$!
    status=0
    wait "$first" || status=1
    wait "$second" || status=1
    wait "$third" || status=1
    exit "$status"
'
