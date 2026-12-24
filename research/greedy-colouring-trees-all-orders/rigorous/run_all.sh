#!/bin/sh
# The proof of the computed part: interval arithmetic and polynomial models with proved error bounds.
# usage: sh run_all.sh DATA [WORK] [quick]    DATA has constants.json, certificate.json and thresholds.txt; WORK is a folder for the programs and tables.
# Needs g++ (C++17), python3 and IEEE-754 double arithmetic. One thread, below 1 GB, two to three minutes. Every program returns 0 only if everything in its part is proved.
# quick: leaves out the parts 6 and 8, which the proof does not need.
set -e
H=$(cd "$(dirname "$0")" && pwd); D=$(cd "$1" && pwd); W=${2:-work}; mkdir -p "$W"; W=$(cd "$W" && pwd)
python3 -I "$H/tables.py" "$D/constants.json" "$W/constants.txt"
python3 -I "$H/cert_export.py" "$D/certificate.json" "$W/certificate.txt"
for p in constants rules deletion longarms selftest; do g++ -std=c++17 -O3 -march=native -ffp-contract=off -o "$W/$p" "$H/$p.cpp"; done
C="$W/constants.txt"; Z="$W/certificate.txt"
echo "== 1 constants";      "$W/constants" "$C"
echo "== 2 pair rules";     "$W/rules" "$C" "$Z" P 0 100000 1.06 .006 600 1000 2e-4 1.3
echo "== 3 root rules";     "$W/rules" "$C" "$Z" R 0 100000 1.06 .006 600 1000 2e-4 1.3
echo "== 4 thresholds";     "$W/deletion" "$C" "$Z" count "$W/nsigma.txt"
echo "== 5 finite list, own thresholds";  NSIGMA="$W/nsigma.txt" "$W/deletion" "$C" "$Z" run 0 100000000 "$W/byroot.txt"
[ "$3" = quick ] || { echo "== 6 finite list, thresholds of check.py"; NSIGMA="$D/thresholds.txt" "$W/deletion" "$C" "$Z" run 0 100000000 "$W/byroot2.txt"; }
echo "== 7 long arms, base trees"; "$W/longarms" "$C" 30
[ "$3" = quick ] || { echo "== 8 self test (not part of the proof)"; "$W/selftest" "$C" "$Z"; }
echo "ALL PARTS PROVED"
