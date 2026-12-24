#!/usr/bin/env bash
# usage: bash verify.sh        a selection, a few minutes
#        bash verify.sh full   everything, see README.md for the time
# PYTHON: the interpreter (needs numpy and mpmath). CXX: the compiler. BUILD: folder for programs, new files and logs (default: a temporary one).
set -euo pipefail
case "$#:${1:-}" in
  0:) MODE=quick ;;
  1:full) MODE=full ;;
  *) echo "usage: bash verify.sh [full]" >&2; exit 2 ;;
esac
cd "$(dirname "${BASH_SOURCE[0]}")/checks"
PY="${PYTHON:-python3}"
CC="${CXX:-g++}"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
if ! command -v "$CC" > /dev/null; then
  echo "NOT CHECKED: no C++ compiler ($CC). Set CXX." >&2
  exit 77
fi
if ! command -v "$PY" > /dev/null; then
  echo "NOT CHECKED: no Python ($PY). Set PYTHON." >&2
  exit 77
fi
if ! "$PY" -c 'import lzma, mpmath, numpy' 2> /dev/null; then
  echo "NOT CHECKED: Python needs the packages numpy and mpmath. Set PYTHON." >&2
  exit 77
fi
if [ -n "${BUILD:-}" ]; then
  mkdir -p "$BUILD"
  B="$(cd "$BUILD" && pwd)"
else
  B="$(mktemp -d)"
  trap 'rm -rf -- "$B"' EXIT
fi
mkdir -p "$B/out" "$B/logs" "$B/altered"
export CLIPAUDIT_BIN="$B" CLIPAUDIT_OUT="$B/out"

# step NAME COMMAND...: runs one program, shows and keeps its output, stops at the first failure; the last line must be ALL OK
step() {
  local name="$1" start=$SECONDS
  shift
  echo "== $name"
  if ! "$@" > "$B/logs/$name.log" 2>&1; then
    cut -c1-400 "$B/logs/$name.log"
    echo "FAILED: $name" >&2
    exit 1
  fi
  cut -c1-400 "$B/logs/$name.log" | tail -n 25
  if [ "$(tail -n 1 "$B/logs/$name.log")" != "ALL OK" ]; then
    echo "FAILED: $name did not finish" >&2
    exit 1
  fi
  echo "   ($((SECONDS - start)) s)"
}
FLAGS=(-O3 -frounding-math -ffp-contract=off -pthread)
"$CC" "${FLAGS[@]}" -o "$B/dpA" dpA.cpp
"$CC" "${FLAGS[@]}" -DSCALE=1000000000 -o "$B/dpA9" dpA.cpp
"$CC" "${FLAGS[@]}" -o "$B/freeA" freeA.cpp
"$CC" "${FLAGS[@]}" -DFLOOR=14 -o "$B/freeG" freeA.cpp
echo "compiled"

step exact_small "$PY" exact_small.py
step random_theorems "$PY" random_theorems.py
step test_lemmas "$PY" test_lemmas.py
step readme_numbers "$PY" readme_numbers.py
step sharp "$PY" sharp.py
step n352 "$PY" n352.py
step closedG "$PY" closedG.py
step closed45 "$PY" closed45.py
step altered "$PY" altered.py "$B/altered"

if [ "$MODE" = quick ]; then
  step check_cert_part "$PY" check_cert.py upto=20000 4 cert_small.txt cert_mid_0.txt cert_mid_1.txt
  step check_G_part "$PY" check_G.py upto=20000 4 cert_G_small_0.txt cert_G_small_1.txt cert_G_mid_0.txt cert_G_mid_1.txt
  step check_fail_part "$PY" check_fail.py upto=6000
  step check_large "$PY" check_large.py
  step check_closedG "$PY" check_closedG.py
  echo "ALL CHECKS PASSED (selection)"
  exit 0
fi

table() { # table PROGRAM FILE FIRST LAST STEP [FIRST LAST STEP ...]: a table of upper bounds for the fair walk
  local prog="$1" file="$2"
  shift 2
  while [ "$#" -gt 0 ]; do
    seq "$1" "$3" "$2" || return 1
    shift 3
  done > "$B/out/thresholds.txt"
  "$B/$prog" 4 $(cat data/horizons.txt) < "$B/out/thresholds.txt" > "$B/out/$file" || return 1
  echo "$file: $(wc -l < "$B/out/$file") values"
  echo "ALL OK"
}
seven() { # the fair walk reaches 7 sqrt t
  echo 7000000 | "$B/freeA" 1 4194304 > "$B/out/free7.txt" || return 1
  cat "$B/out/free7.txt"
  echo "ALL OK"
}
# Every file is made again, and from here on the programs read the new files.
cp data/horizons.txt data/gparams.txt "$B/out/"
export CLIPAUDIT_DATA="$B/out"
# first program (A)
step small "$PY" small.py
step mid0 "$PY" mid.py 0 1000000 1.15
step mid1 "$PY" mid.py 1 1000000 1.15
step freeA table freeA free_table.txt 2030000 4510000 20000
step free7 seven
step large "$PY" large.py 1/250
step allalpha "$PY" allalpha.py 2 420
step failall "$PY" failall.py
step ranges_500 "$PY" ranges.py 1/500
step ranges_1000 "$PY" ranges.py 1/1000
step ranges_200 "$PY" ranges.py 1/200
step fixed_large "$PY" fixed_large.py
step exactfail "$PY" exactfail.py
step G_small0 "$PY" stairG.py small 0
step G_small1 "$PY" stairG.py small 1
step G_mid0 "$PY" stairG.py mid 0
step G_mid1 "$PY" stairG.py mid 1
step freeG table freeG freeG_table.txt 1900000 3000000 5000 3010000 4500000 10000 4525000 6000000 25000 6100000 11000000 100000
step largeG "$PY" largeG.py
step betatab "$PY" betatab.py
# second program (B)
step check_cert "$PY" check_cert.py 4 cert_small.txt cert_mid_0.txt cert_mid_1.txt
step check_allok "$PY" check_allok.py
step check_fail "$PY" check_fail.py
step check_free "$PY" check_free.py 4
step check_large "$PY" check_large.py
step check_ranges "$PY" check_ranges.py 4
step check_G "$PY" check_G.py 4 cert_G_small_0.txt cert_G_small_1.txt cert_G_mid_0.txt cert_G_mid_1.txt
step check_freeG "$PY" check_freeG.py 4
step check_largeG "$PY" check_largeG.py
step check_closedG "$PY" check_closedG.py
step check_beta "$PY" check_beta.py 4
# the published files must be the ones just made
unset CLIPAUDIT_DATA
step same "$PY" same.py "$B/out"
echo "ALL CHECKS PASSED (full)"
