#!/bin/bash
# Checks the results of ../extension.md in a temporary copy, so nothing is
# written into this folder.
#
#   bash verify.sh
#   FULL=1 bash verify.sh      also runs the longest step (about a minute more)
#
# Always run: the two knots. This needs only python3 (3.12).
# Run only if the tools are found: the C++ search (g++), and the programs that
# need python-flint, numpy, sympy, regina and snappy. PYTHON names the
# interpreter that has these packages. The versions we used are in packages.txt.
set -eu
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
PYTHON="${PYTHON:-python3}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp -r . "$work/copy"
cd "$work/copy/extension"
skipped=""
has() { "$PYTHON" -c "import $1" >/dev/null 2>&1; }
same() { cmp "$1" "$2"; tail -n 1 "$1" | cut -c1-150; }

echo "== The knots 10_32 and 12n_783"
python3 -B newknots.py

if command -v g++ >/dev/null; then
  echo "== First search, two orders of branching for each cutoff (double precision)"
  g++ -O2 -std=c++17 enumerate.cpp -o "$work/enumerate"
  mv logs/cpp logs/cpp.recorded
  for spec in "0.0893 o" "0.0869 n"; do
    read -r cutoff class <<<"$spec"
    for order in 1 2; do
      echo "== $cutoff $class heur $order"
      "$work/enumerate" "$cutoff" "$class" strip "$work/cert-$cutoff-$class-$order.txt" 40 "$order" 2>&1
    done
  done > logs/cpp
  cmp logs/cpp logs/cpp.recorded
  grep -E '^(==|nodes|maxn|survivor)' logs/cpp
  python3 -B - "$work" <<'P'
import lzma, sys
from pathlib import Path
files = sorted(Path('.').glob('cert-*.txt.xz'))
if len(files)!=4: sys.exit('certificates missing')
for f in files:
    if lzma.decompress(f.read_bytes())!=(Path(sys.argv[1])/f.stem).read_bytes():
        sys.exit('certificate differs: '+f.name)
    print('the search writes', f.stem, 'again, byte for byte')
P
else
  skipped="$skipped first-search(g++)"
fi

if has flint; then
  echo "== The inequalities of the first search in ball arithmetic"
  "$PYTHON" -B leafcheck.py cert-0.0893-o-{1,2}.txt.xz:0.0893 cert-0.0869-n-{1,2}.txt.xz:0.0869
else
  skipped="$skipped inequalities(flint)"
fi

if has "flint, numpy"; then
  for class in general oriented; do
    echo "== Second search, independent program, $class class"
    mv "logs/$class" "logs/$class.recorded"
    "$PYTHON" -B frontier.py "$class" > "logs/$class"
    same "logs/$class" "logs/$class.recorded"
  done
else
  skipped="$skipped second-search(flint,numpy)"
fi

if has regina; then
  echo "== The tables found by both searches, their topology and double covers"
  "$PYTHON" -B tables.py > "$work/tables"
  same "$work/tables" logs/tables
  if has "flint, numpy, sympy"; then
    echo "== Geometry and the common volume"
    "$PYTHON" -B stationary.py > "$work/stationary"
    grep '^V' "$work/stationary"
  else
    skipped="$skipped geometry(flint,numpy,sympy)"
  fi
else
  skipped="$skipped tables(regina) geometry(regina)"
fi

if has "flint, snappy"; then
  echo "== The common volume by a second method"
  "$PYTHON" -B samevolume.py
else
  skipped="$skipped second-volume-check(flint,snappy)"
fi

if [ "${FULL:-0}" = 1 ]; then
  echo "== The exact program of the main theorem at the two higher cutoffs"
  cp ext_nonor.py ext_orient.py surv.json surv17.json ..
  (cd .. && python3 -B ext_nonor.py 86900) > "$work/engine-n"
  (cd .. && python3 -B ext_orient.py 89300) > "$work/engine-o"
  same "$work/engine-n" logs/engine-n
  same "$work/engine-o" logs/engine-o
else
  skipped="$skipped exact-program(FULL=1)"
fi

if [ -n "$skipped" ]; then echo "Skipped, with what is needed:$skipped"; fi
echo "ALL CHECKS THAT WERE RUN PASSED"
