#!/bin/sh
# Rerun the checks, one process at a time, in a temporary copy, and compare the output with the stored .log files.
#   sh check/run.sh         a few seconds on one core
#   sh check/run.sh long    also the large case with 720 leaves and the referee's programs, about half a minute
# Needs Python 3.10 or later. The long version also needs numpy and less than 1 GB of memory. No network.
# PYTHON selects the Python program. With LOGS set to a directory, the output is written there instead of being compared.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
check() {
    nice "$py" -B "$1.py" > new.txt
    if [ -n "${LOGS:-}" ]; then mkdir -p "$LOGS/$2"; cp new.txt "$LOGS/$2$1.log"; echo "$2$1.log: written"
    else diff "$here/$2$1.log" new.txt; echo "$2$1.log: output matches"; fi
}
nice "$py" -B figure.py | cmp - "$here/../figure.svg"
echo "figure.svg: reproduced"
for name in example grouped balance reduction quartets; do check $name ""; done
if [ "${1:-}" = long ]; then
    check large ""
    cd referee
    for name in trees_check p5_check quartets_check; do check $name referee/; done
fi
echo "ALL CHECKS PASS"
