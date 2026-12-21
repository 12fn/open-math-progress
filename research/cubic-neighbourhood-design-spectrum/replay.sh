#!/bin/bash
# Run in an independent working directory under this project, containing
# the sources, run/build scripts and a relative link to base.
set -euo pipefail
mkdir census logs
for app in gen mass tally ix exact skip; do
 ./build "$app"
done
./run bash controls.sh >control.log 2>&1
./run bash recheck.sh >recheck.log 2>&1
for g in 5 6; do
 ./run ./gen "$g" 2>"g$g.log"
 ./run ./mass "$g" census/g"$g"-* >>mass.log
 ./run ./tally "$g" >"tally$g.log"
 test "$(awk -v g="$g" '$1==g{print $3}' mass.log)" = "$(awk '{print $2}' "tally$g.log")"
done
./run python3 batches.py exact 4 'g5-*' 20
./run python3 batches.py exact 4 'g6-*' 4
./run python3 batches.py ix 4 'g5-002?,g5-003?'
./run python3 batches.py skip 4 'g?-*'
./run python3 certify.py build
