#!/bin/bash
# usage: runall.sh jobsfile timeout_sec ; runs 4 at a time
V=../../../../../../../$VENVREL
TL=$2
cat "$1" | xargs -P4 -L1 bash -c 'timeout '"$TL"' "$PY" one.py "$0" "$1" "$2" || echo "$0 $1 $2 TIMEOUT '"$TL"'"'
