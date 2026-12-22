#!/bin/bash
set -euo pipefail
export ROOT="$PWD" TMPDIR="$PWD/tmp" HOME="$PWD/userdir" XDG_CACHE_HOME="$PWD/userdir/.cache" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export PATH="$ROOT/env/bin:$PATH"
cd paper/audit-opus
g++ -O2 -std=c++17 enumerate.cpp -o enumerate
specs=()
for params in '0.0893 o' '0.0869 n'; do
 read -r b p <<<"$params"
 for mode in 1 2; do
  c=cert-$b-$p-$mode.txt
  echo "== $b $p heur $mode"
  ./enumerate "$b" "$p" strip "$c" 40 "$mode"
  xz -dc "$c".xz | cmp - "$c"
  specs+=("$c:$b")
 done
done >enumerate.log 2>&1
cp enumerate.log "$ROOT/logs/cpp"
python -u leafcheck.py "${specs[@]}" >"$ROOT/logs/arb" 2>&1
