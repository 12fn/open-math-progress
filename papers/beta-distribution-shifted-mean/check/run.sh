#!/bin/sh
# sh check/run.sh         tests of the hand proof, and the interval certificate for b >= 1 with two programs. Under a minute.
# sh check/run.sh long    also the certificate for b < 1, u >= 1/5, with two programs. About six minutes in all.
# One process at a time, little memory, no network. Writes nothing in this folder: the programs are compiled in a temporary folder.
# Needs Python 3.9 or later (standard library only) and a C++ compiler. PYTHON and CXX select them.
set -u
py=${PYTHON:-python3}
cxx=${CXX:-g++}
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || exit 1
tmp=$(mktemp -d) || exit 1
clean() { rm -f "$tmp/cert" "$tmp/own" "$tmp/plant1" "$tmp/plant2" "$tmp/plant3" "$tmp/out"; rmdir "$tmp"; }
fail() { echo "CHECKS FAILED: $1"; clean; exit 1; }
command -v "$cxx" > /dev/null || fail "no C++ compiler; set CXX"

echo "== tests of the hand proof (tests, not proofs)"
nice "$py" -I -B "$root/check/check.py" > "$tmp/out" || { cat "$tmp/out"; fail "check.py found an error"; }
cat "$tmp/out"
grep -q "^ALL TESTS PASS$" "$tmp/out" || fail "a test failed"
diff "$root/check/logs/check.log" "$tmp/out" || fail "the output differs from check/logs/check.log"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"

echo "== compile"
"$cxx" -O2 -ffp-contract=off -o "$tmp/cert" "$root/check/cert.cpp" || fail "cert.cpp does not compile"
"$cxx" -O2 -ffp-contract=off -frounding-math -o "$tmp/own" "$root/check/own.cpp" || fail "own.cpp does not compile"

echo "== the inequality at six points: lower bound of cert.cpp, value of beta.py"
nice "$py" -I -B "$root/check/check.py" points > "$tmp/out" || fail "points"
while read -r x z u value; do
  low=$(nice "$tmp/cert" point 4096 "$x" "$z" "$u")
  echo "X=$x z=$z u=$u: $low $value"
  "$py" -I -c "import sys; l, v = map(float, sys.argv[1:]); sys.exit(not 0 < v - l < 2e-4)" "$low" "$value" || fail "the values do not agree"
done < "$tmp/out"

certify() { # word that must appear, command
  word=$1; shift
  nice "$@" > "$tmp/out" || { cat "$tmp/out"; fail "certificate"; }
  tail -n 3 "$tmp/out"
  grep -q "^$word$" "$tmp/out" || fail "certificate"
}
echo "== certificate for b >= 1, first program"
certify CERTIFIED "$tmp/cert" big 64
echo "== certificate for b >= 1, second program, by the referee session"
certify CLOSED "$tmp/own" 1 0 0 4.75 .125 64 128 24
grep -q "at u=1/X1: 1$" "$tmp/out" || fail "second program, bound for X"

echo "== planted errors in cert.cpp"
for k in 1 2 3; do
  "$cxx" -O2 -ffp-contract=off -DPLANT=$k -o "$tmp/plant$k" "$root/check/cert.cpp" || fail "planted error $k does not compile"
  if nice "$tmp/plant$k" big 64 > "$tmp/out"; then fail "planted error $k was not noticed"; fi
  grep -q "^NOT CERTIFIED$" "$tmp/out" || fail "planted error $k"
  echo "planted error $k noticed: $(grep undecided "$tmp/out")"
done
if nice "$tmp/cert" small 256 0.15 11.75 12.25 > "$tmp/out"; then fail "u = 0.15 cannot be certified for b < 1"; fi
echo "b < 1, u >= 0.15 is refused, as it should be: $(grep undecided "$tmp/out")"

if [ "${1:-}" = long ]; then
  echo "== certificate for b < 1, u >= 0.1999, first program, two parts"
  certify CERTIFIED "$tmp/cert" small 1024 0.1999 0 9
  certify CERTIFIED "$tmp/cert" small 1024 0.1999 9 12.75
  grep -q "X >= 12.75: yes$" "$tmp/out" || fail "Case B beyond X = 12.75"
  echo "== the same, second program, two parts"
  certify CLOSED "$tmp/own" 0 0.1999 0 6 .125 128 256 26
  certify CLOSED "$tmp/own" 0 0.1999 6 12.75 .125 512 512 26
  grep -q "^u0>=G(X1): 1$" "$tmp/out" || fail "second program, Case B"
fi
clean
echo "ALL CHECKS PASS"
