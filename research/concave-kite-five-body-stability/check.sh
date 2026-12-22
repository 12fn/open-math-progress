#!/bin/sh
# Rerun the checks in a temporary copy, one process at a time.
# "sh check.sh all" adds the numerical programs and the referee's programs.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/." "$tmp"
cd "$tmp"
nice python3 -B point.py | diff point.out -
g++ -std=c++17 -O2 -ftrapv map.cpp -o map
nice ./map | diff map.out -
nice python3 -B summary.py | diff summary.out -
diff "$here/columns.csv" columns.csv
echo "CERTIFICATES PASS"
if [ "${1:-}" = "all" ]; then
  # Floating-point output may differ in the last digits on other machines.
  nice python3 -B raw.py
  g++ -std=c++17 -O2 survey.cpp -o survey
  nice ./survey | diff survey.out -
  nice python3 -B plot.py
  cd audit
  nice python3 -B r1_point.py
  nice python3 -B r5_iv.py | diff r5_iv.out -
  g++ -std=c++17 -O2 r2_cover.cpp -o r2
  g++ -std=c++17 -O2 r7_mixed.cpp -o r7
  res=0.000244140625
  { nice ./r2 N $res cover_N.txt; nice ./r2 P $res cover_P.txt; } | diff r2_cover.out -
  nice ./r7 M $res cover_M.txt | diff r7_mixed.out -
  for k in N P M; do python3 -B strip.py cover_$k.txt; done
  nice python3 -B r3_more.py
  nice python3 -B r6_window.py
  echo "ALL PROGRAMS RAN"
fi
