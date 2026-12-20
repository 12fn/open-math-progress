#!/bin/sh
# From the project directory, use ./scope ./run.sh check [indices...]
set -eu
mode=$1
shift
case "$mode" in
    make|check) ;;
    *) echo 'mode must be make or check' >&2; exit 2 ;;
esac
mkdir -p cert tmp
if [ "$#" = 0 ]; then set -- $(seq 1 66); fi
for i do
    echo "Row $i"
    src=$(sed -n "${i}p" sources.txt)
    summary=cert/$i.txt
    raw=tmp/work.bin
    ./search "$src" "$raw" > tmp/work.log
    python3 summarize.py tmp/work.log > tmp/work.txt
    if [ "$mode" = make ]; then
        cp tmp/work.txt "$summary"
        cp tmp/work.log "tmp/$i.log"
    fi
    cmp tmp/work.txt "$summary"
    ./verify "$summary" "$raw"
    rm "$raw"
done
