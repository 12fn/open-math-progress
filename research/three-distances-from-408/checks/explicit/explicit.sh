#!/usr/bin/env bash
# Builds the explicit circles of proof.md, 5.1. Every circle is counted by ../count.cpp before its order is logged.
# usage: explicit.sh BIN LOGS part A ... H      builds all orders of one part that are not yet in LOGS/part.txt
#        explicit.sh BIN LOGS order N           builds one listed order the way ../logs lists it (set SAVE to a folder to keep the circle)
# BIN: folder with the compiled programs count, cover and arc.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); export CHECKS="$here/.." COUNT="$1/count"; bin=$1; logs=$2; what=$3; arg=$4
mkdir -p "$logs"
cover(){ "$bin/cover" "$@"; }
two(){ if [ "$1" = 64 ] || [ "$1" = 128 ]; then echo "$here/c$1.txt"; else echo row; fi; }   # two circles per complete group for 64 and 128
if [ "$what" = order ]; then
  line=$(grep -h "^$arg " "$here"/../logs/[A-DFGH].txt | head -1 || true)
  if [ -n "$line" ]; then read -r n t cp _ <<< "$line"; cover "$t" "$(two "$t")" "$cp" "$n" "$n" 43 "$logs/order-$arg.txt" 8
  else read -r n t cp k _ <<< "$(grep -h "^$arg " "$here/../logs/E.txt")"; "$bin/arc" "$t" "$cp" "$k" "$n" "$n" "$logs/order-$arg.txt" 2> /dev/null; fi
  grep -q "^$arg " "$logs/order-$arg.txt" || { echo "order $arg was not built" >&2; exit 1; }
  exit 0
fi
[ "$what" = part ] || { echo "unknown argument" >&2; exit 2; }
L="$logs/$arg.txt"
case $arg in
A) for t in 16 19 23 25 27 29 31 32; do for cp in 0 1; do [ "$t.$cp" = 16.0 ] || cover $t row $cp 256 1057 43 "$L" 4; done; done;;
B) cover 37 row 0 1058 1443 43 "$L" 4; cover 41 row 0 1058 1499 43 "$L" 4; cover 64 "$(two 64)" 0 1500 2433 43 "$L" 8;;
C) cover 128 "$(two 128)" 0 2430 3000 43 "$L" 8;;
D) cover 128 "$(two 128)" 0 3301 3950 43 "$L" 8;;
E) while read -r z; do "$bin/arc" $z "$L"; done <<< $'19 1 20 356 371\n19 0 19 346 355\n19 0 19 345 345\n23 1 19 421 423';;
F) for cp in 0 1; do cover 17 row $cp 256 407 43 "$L" 4; done;;
G) cover 128 "$(two 128)" 0 3950 4487 43 "$L" 8;;
H) cover 128 "$(two 128)" 0 3000 3300 43 "$L" 8;;
*) echo "unknown part" >&2; exit 2;;
esac 2> "$logs/$arg.messages"
