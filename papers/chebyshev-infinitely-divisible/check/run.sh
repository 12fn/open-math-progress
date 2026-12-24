#!/bin/sh
# sh check/run.sh         the range c >= 1 of Bickel and Krieger, the constants of the hand part, tests, planted errors. About two minutes.
# sh check/run.sh full    also 1/20 <= c <= 1. About twelve minutes more. Together with the proof in the paper this gives every c > 0.
# One process at a time, less than 100 MB of memory, no network. Everything is written to a temporary folder.
# Needs Python 3.9 or later without packages and a C++17 compiler on x86-64. PYTHON and CXX select the programs.
set -u
unset PLANT
py=${PYTHON:-python3}
cxx=${CXX:-g++}
here=$(cd "$(dirname "$0")" > /dev/null && pwd) || exit 1
tmp=$(mktemp -d) || exit 1
cd "$tmp" || exit 1
clean() { cd / && rm -f "$tmp/small" "$tmp/large" "$tmp/testfn" "$tmp/hand" "$tmp/ver" "$tmp/hver" "$tmp/out" "$tmp/values.txt"; rmdir "$tmp"; }
fail() { echo "CHECKS FAILED: $1"; clean; exit 1; }
command -v "$cxx" > /dev/null || fail "no C++ compiler; set CXX"
python() { nice "$py" -I -B "$@"; }
for p in small large testfn hand; do
  "$cxx" -std=c++17 -O2 -Wall -ffp-contract=off -o $p "$here/$p.cpp" || fail "compiler"
done

echo "== Appendix A (lam >= 400) and Lemma 3(b): the constants with interval arithmetic"
nice ./hand > out || { grep BAD out; fail "a constant is wrong"; }
grep "S(h) on" out; echo "$(grep -c '^ok' out) constants confirmed"

echo "== the programs against own formulas in floating point. Tests, not proofs"
python "$here/check.py" || fail "check.py"
for p in small large testfn; do
  nice ./$p values > values.txt || fail "values"
  python "$here/check.py" $p values.txt || fail "an enclosure of $p.cpp is wrong"
done
python "$here/../figure/figure.py" check || fail "figure.py found a difference"

echo "== planted errors. Who notices them?"
plant() { # program, number, detector, short run, description
  PLANT=$2 nice ./$1 values > values.txt
  if ! python "$here/check.py" "$1" values.txt > out; then seen=values
  elif ! PLANT=$2 nice ./$1 $4 > out; then seen=program
  else seen=nobody; fi
  echo "$1, error $2, noticed by $seen: $5"
  [ "$seen" = "$3" ] || fail "expected: $3"
}
plant small 1 values 0 "A too large by the factor 1.0001"
plant small 2 values 0 "a stronger bound, by .001 lam, is claimed"
plant small 3 values 0 "t^2/2 instead of kappa on the negative part"
plant small 4 values 0 "tangent term too large by the factor 1.0001"
plant small 5 values 0 "a term of the derivative in theta is missing"
plant small 6 values 0 "wrong factor .99 in the second derivative in y"
plant small 7 nobody 0 "jumps y >= 6 are left out"
plant large 1 values 0 "A too large by the factor 1.0001"
plant large 2 values 0 "tangent term too large by the factor 1.0001"
plant large 3 values 0 "a term of the derivative in lam is missing"
plant large 4 values 0 "9.99 instead of 10 in Lemma 5"
plant large 5 values 0 "the term at s = 1 in Lemma 5 is missing"
plant large 6 values 0 "the term at s0 in Lemma 5 is missing"
plant testfn 1 values 1 "K4 too large by 5 percent"
plant testfn 2 values 1 "A too small by .02"
echo "== false claims that the programs themselves have to reject"
PLANT=8 nice ./small 0 > out && fail "a bound that is stronger by .05 lam was proved"
tail -n 1 out | cut -c 1-60
PLANT=7 nice ./large 0 > out && fail "D > .01 was proved"
tail -n 1 out | cut -c 1-60
PLANT=1 nice ./testfn 1 > out && fail "a wrong test function was accepted"
tail -n 1 out | cut -c 1-60

run() { nice "$@" > out || { cat out; fail "$*"; }; cat out; }
echo "== c >= 1, that is lam <= 1. Proof"
if [ "${1:-}" = full ]; then run ./testfn; else run ./testfn 1; fi
for c in 0 1 2 3 4 5; do run ./small $c; done

if [ "${1:-}" = full ]; then
  echo "== 1 <= lam <= 3"
  run ./small 6
  for k in 1 2; do run ./small 7 $k 2; done
  for k in 1 2 3; do run ./small 8 $k 3; done
  echo "== 3 <= lam <= 400"
  run ./large all
fi
echo "== second program, by the AI session that refereed the computer part"
second=run
if grep -q avx512dq /proc/cpuinfo 2> /dev/null && grep -q avx512vl /proc/cpuinfo; then
  for p in ver hver; do "$cxx" -std=c++17 -O2 -march=native -w -o $p "$here/second/$p.cpp" || fail "compiler"; done
  run ./hver
  for c in 0 1 2 3 4 5 6 7; do run ./ver $c; done
  if [ "${1:-}" = full ]; then for r in "3 40" "40 150" "150 270" "270 400"; do run ./ver 10 .05 0 $r; done; fi
else
  echo "NOT RUN: it needs a processor with AVX-512 (F, DQ and VL)"; second=missing
fi
clean
if [ $second = run ]; then echo "ALL CHECKS PASS"; else echo "ALL CHECKS PASS, but the second program was NOT RUN"; fi
