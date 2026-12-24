#!/usr/bin/env bash
# Runs the checks of this page. No network. Nothing is written outside a temporary folder. One job at a time, one core.
#   bash verify.sh        about a minute, below 1 GB. Needs Python 3.10 with numpy, scipy and sympy
#   bash verify.sh full   everything: also ten times longer random runs, and slow_six.cpp (needs a C++17 compiler)
#   PYTHON and CXX name another Python or compiler.
# Exit 0: everything passed. 1: a check failed. 64: unknown argument. 77: a tool is missing.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE= PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 LC_ALL=C.UTF-8
MODE=${1:-default}
if [ $# -gt 1 ] || { [ "$MODE" != default ] && [ "$MODE" != full ]; }; then echo "usage: bash verify.sh [full]" >&2; exit 64; fi
PY=${PYTHON:-python3}; CC=${CXX:-g++}
command -v "$PY" >/dev/null || { echo "missing: $PY" >&2; exit 77; }
"$PY" -c 'import sys; sys.exit(sys.version_info<(3,10))' || { echo "missing: Python 3.10 or newer" >&2; exit 77; }
"$PY" -c 'import numpy, scipy.optimize, sympy' 2>/dev/null || { echo "missing: the Python packages numpy, scipy and sympy" >&2; exit 77; }
if [ "$MODE" = full ]; then command -v "$CC" >/dev/null || { echo "missing: a C++ compiler ($CC)" >&2; exit 77; }; fi
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
trap 'echo "CHECK FAILED near line $LINENO" >&2' ERR
fail(){ echo "CHECK FAILED: $*" >&2; exit 1; }
step(){ echo; echo "== $*"; }

# Every program asserts its numbers and how often each case was reached, and stops with an error if one is wrong.
step "Examples of the page, with a model written from the paths of the workers"
"$PY" checks/check_page.py
"$PY" checks/draw_picture.py
step "Identities, symbolic"
"$PY" checks/check_identities.py
step "A second model that moves the workers event by event: three workers, first family, Theorem 7"
"$PY" checks/check_model.py
step "The table of trapped lines in README.md"
"$PY" checks/check_table.py
step "Lemma 8 and Theorem 9"
"$PY" checks/check_energy.py
step "Four workers, and the cycles of Theorem 12"
"$PY" checks/check_four.py
step "Theorem 13"
"$PY" checks/check_second.py
step "Theorem 14"
"$PY" checks/check_first_worker.py

step "Altered statements must be rejected"
N=0
# rejects MESSAGE FILE SED PROGRAM WHAT: in a copy of the page, FILE is altered by SED; PROGRAM must stop with the assertion MESSAGE
rejects(){
  rm -rf -- "$T/page"; mkdir "$T/page"; cp -R checks README.md picture.svg "$T/page/"
  sed -e "$3" "$2" > "$T/page/$2"
  if cmp -s "$2" "$T/page/$2"; then fail "alteration had no effect: $5"; fi
  if "$PY" "$T/page/checks/$4" > "$T/altered.out" 2>&1; then fail "NOT rejected: $5"; fi
  tail -n 1 "$T/altered.out" | grep -F AssertionError | grep -qF -- "$1" || { tail -n 3 "$T/altered.out" >&2; fail "rejected for another reason: $5"; }
  N=$((N+1)); echo "rejected: $5"
}
C=checks/check_page.py
rejects "the start does not come back" $C 's/^ ((4, 1, 9, 8, 10),/ ((4, 1, 9, 8, 11),/' check_page.py "the trap of (4,1,9,8,10) with the last speed changed to 11"
rejects "output on the cycle" $C 's/F(405, 416)/F(404, 416)/' check_page.py "a wrong output for (4,1,9,8,10)"
rejects "who is blocked" $C 's/\[\[1\], \[1\], \[\]\]/[[1], [], [1]]/' check_page.py "a wrong blocking pattern for (4,1,9,8,10)"
rejects "root test" $C 's/if sum(v\[:-1\]) < v\[-1\]/if sum(v[:-1]) < 2 * v[-1]/' check_page.py "Theorem 7 with 2 v_n in place of v_n"
rejects "root test" $C 's/ and v\[0\] \* (v\[0\] - v\[1\]) < v\[1\] \* (v\[-1\] - v\[-2\])//' check_page.py "Theorem 14 without its inequality"
rejects "Theorem 1 against the root test" checks/check_model.py 's/v\[1\]<v\[0\]+v\[2\]/v[1]<2*v[0]+v[2]/' check_model.py "Theorem 1 with v_2 < 2 v_1 + v_3"
rejects "smallest value of K" checks/check_four.py 's/C=8\*A\/9/C=A/' check_four.py "the multiplier of Theorem 11 up to v_1 = v_3 in place of 8/9 of v_3"
rejects "the printed table differs" README.md 's/| 0\.7562 |/| 0.7526 |/' check_table.py "a wrong number in the table of trapped lines"
rejects "picture.svg is not the drawing" picture.svg 's/M150\.0/M151.0/' draw_picture.py "a shifted line in the picture"
[ "$N" -eq 9 ] || fail "not all alterations were tried"
echo "$N altered statements rejected"
for f in checks/*.py; do
  if "$PY" -O "$f" > "$T/o.txt" 2>&1; then fail "$f runs with python -O"; fi
  grep -qF 'run without -O' "$T/o.txt" || fail "$f does not refuse python -O"
done
echo "all programs refuse to run with python -O, which would switch the checks off"

if [ "$MODE" = full ]; then
  step "Longer random runs"
  "$PY" checks/check_page.py long
  step "Six slow lines of four workers, floating point"
  "$CC" -O2 -std=c++17 -o "$T/slow_six" checks/slow_six.cpp
  "$T/slow_six" > "$T/slow.txt" || fail "slow_six.cpp"
  cat "$T/slow.txt"
  grep -qx "ALL OK" "$T/slow.txt" || fail "slow_six.cpp did not finish"
fi

echo
[ "$MODE" = full ] || echo "Not run in this mode: the longer random runs and slow_six.cpp."
echo "ALL CHECKS OF THE MODE \"$MODE\" PASSED in $SECONDS s"
