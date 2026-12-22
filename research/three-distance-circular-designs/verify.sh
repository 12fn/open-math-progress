#!/bin/sh
set -eu
python3 check.py rows.txt 17 33
python3 auxiliary.py
python3 mutate.py
for mode in "$@"; do
    case "$mode" in
        examples) python3 demo.py 243 729 1215 2187 3645 ;;
        lean) sh lean/run.sh ;;
        *) echo "usage: sh verify.sh [examples] [lean]" >&2; exit 1 ;;
    esac
done
