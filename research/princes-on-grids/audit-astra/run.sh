#!/bin/sh
# Python 3.10+ standard library. One sequential process at a time.
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
for name in lines check_grids search compare
do
    log="$name.log"
    if [ "$name" = check_grids ]; then log=grids.log; fi
    python3 -EB "$name.py" > "$log"
    tail -n 1 "$log"
done
