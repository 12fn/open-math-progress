#!/bin/bash
# Optional reconstruction, one worker. Run inside a MemoryMax=6G scope.
# No certificates are overwritten. Floating-point trajectories may vary.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/search/run.XXXXXXXX")
echo "Saving output to $out"
export TMPDIR="$out"
g++ -O3 -ffast-math -march=native search/find.cpp -o "$out/find"
for name in cuts extra mix; do
  g++ -O3 -march=native "search/$name.cpp" -o "$out/$name"
done
for n in 13 14 15 17 19; do
  case "$n" in
    13|14) args=(6 2500 180000 0.4 0.01 1.42 0.05 1 7) ;;
    *) args=(5 900 600000 0.28 0.009 1.12 0.38 1 8) ;;
  esac
  "$out/find" "$n" "${args[@]}" > "$out/$n.log"
  tail -n "$n" "$out/$n.log" > "$out/$n.grid"
  case "$n" in
    13) args=(extra 8 57.9999 35 110 0.000001) ;;
    14|15) args=(cuts 6 0 5 40) ;;
    17) args=(extra 9 94.99995 52 120 0.000001) ;;
    19) args=(extra 9 116.99995 52 120 0.000001) ;;
  esac
  "$out/${args[0]}" "$n" "${args[@]:1}" > "$out/$n.steps"
  awk '/^U / {s=""} {s=s $0 ORS} END {printf "%s",s}' "$out/$n.steps" > "$out/$n.bound"
  case "$n" in
    13) "$out/mix" 13 20 150000 175 < "$out/13.bound" > "$out/13.mix" ;;
    17) "$out/mix" 17 24 1860000 110 < "$out/17.bound" > "$out/17.mix" ;;
  esac
done
for file in "$out"/*.{grid,bound,mix}; do
  name=${file##*/}
  cmp "$file" "certificates/$name" || echo "Different search output at $name"
done
