#!/usr/bin/env bash
# Runs the checks from this folder, without network. "bash verify.sh full" adds the long searches
# and the long computations for shoes. See README.md.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE= OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
PY="${PYTHON:-python3}"
mode="${1:-quick}"
if [ $# -gt 1 ]; then echo "usage: bash verify.sh [full]" >&2; exit 2; fi
case "$mode" in quick|full) ;; *) echo "usage: bash verify.sh [full]" >&2; exit 2 ;; esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
skipped=0
has() { "$PY" -c "import $1" 2> /dev/null; }
skip() { echo "SKIPPED: $1"; skipped=1; }
must_fail() {                       # must_fail "text that has to appear" command...
  local want="$1" code=0
  shift
  "$@" > "$tmp/out" 2>&1 || code=$?
  tail -n 1 "$tmp/out"
  if [ "$code" -ne 1 ] || ! grep -q "$want" "$tmp/out"; then
    echo "An altered statement was not rejected as it should be: $*" >&2
    exit 1
  fi
  echo "   rejected, as it should be"
}

echo "== Worked example and tables"
"$PY" checks/example.py

flint=0; sci=0; mp=0
if has flint; then flint=1; fi
if has numpy && has scipy && has mpmath; then sci=1; fi
if has mpmath; then mp=1; fi

if [ "$mp" = 1 ]; then
  echo "== Theorem A7 and the fair coin, tests written for this page"
  "$PY" checks/second_reading.py
  "$PY" checks/second_reading.py --altered
  echo "== Referee: the paper's table"
  "$PY" audit-opus/ref_table.py
else
  skip "second_reading.py, ref_table.py (need mpmath)"
fi

if [ "$flint" = 1 ] && [ "$sci" = 1 ]; then
  echo "== Both constants"
  "$PY" checks/constants.py
  echo "== Lemma S5 (part of the proof of Conjecture 5)"
  "$PY" checks/shoes_boxes.py 0.01 arb
  must_fail "FAILED: Dhat" "$PY" checks/shoes_boxes.py 0.01 limit=0.1965
  echo "== Lemma S6 (part of the proof of Conjecture 5)"
  "$PY" checks/shoes_small_eps.py 0.01 2500 1800 1800 120
  must_fail "FAILED for eps" "$PY" checks/shoes_small_eps.py 0.01 2500 1800 1800 120 lower=0.001
  echo "== Referee: Lemma S6 again, with another program"
  "$PY" audit-opus/ref_s6b.py 0.01 3000 300 > "$tmp/s6b"
  tail -n 1 "$tmp/s6b"
  grep -q "^WORST.*CERTIFIED" "$tmp/s6b"
  "$PY" audit-opus/ref_tail.py
else
  skip "constants.py, shoes_boxes.py, shoes_small_eps.py, ref_s6b.py, ref_tail.py (need python-flint, numpy, scipy, mpmath). THE COMPUTER PART OF CONJECTURE 5 WAS NOT FULLY CHECKED."
fi

if command -v g++ > /dev/null; then
  echo "== Referee: Lemma S5 again, with another program"
  g++ -O2 -frounding-math -o "$tmp/s5b" audit-opus/ref_s5b.cpp
  "$tmp/s5b" 0.00999 > "$tmp/s5b.out"
  cat "$tmp/s5b.out"
  grep -q "^CERTIFIED" "$tmp/s5b.out"
  sed 's/L=0.199808674053;/L=0.1965;/' audit-opus/ref_s5b.cpp > "$tmp/altered.cpp"
  if cmp -s "$tmp/altered.cpp" audit-opus/ref_s5b.cpp; then
    echo "The altered program is not altered." >&2
    exit 1
  fi
  g++ -O2 -frounding-math -o "$tmp/altered" "$tmp/altered.cpp"
  "$tmp/altered" 0.00999 > "$tmp/altered.out" || true
  grep "^FAILED" "$tmp/altered.out"
  echo "   limit 0.1965 rejected, as it should be"
else
  skip "ref_s5b.cpp (needs g++)"
fi

if [ "$sci" = 1 ]; then
  echo "== Tests of the statements and lemmas, no part of the proof"
  "$PY" checks/check_socks.py 1500 1
  "$PY" checks/check_shoes.py 400 1
  "$PY" checks/check_lemmas.py
  "$PY" audit-opus/ref_chk.py
  "$PY" audit-opus/ref_rate.py
  if [ "$mode" = full ]; then
    "$PY" checks/check_socks.py 1500 2
    "$PY" audit-opus/ref_socks.py
    "$PY" audit-opus/ref_shoes.py
  else
    echo "Not run: the long searches. Use: bash verify.sh full"
  fi
else
  skip "check_socks.py, check_shoes.py, check_lemmas.py, ref_chk.py, ref_rate.py (need numpy, scipy, mpmath)"
fi

# ---- Shoes with every number of colours (shoes-every-n.md) ----
E=checks-every-n; S=checks-every-n/second; bin="$tmp/bin"; mkdir "$bin"
expect() {                          # expect "last line but one" command...   needs exit code 0, that line, and "ALL OK" at the end
  local want="$1" code=0 log
  shift
  log=$(mktemp "$tmp/log.XXXXXX")
  "$@" > "$log" 2>&1 || code=$?
  if [ "$code" -ne 0 ] || [ "$(tail -n 1 "$log")" != "ALL OK" ] || ! grep -qxF -- "$want" "$log" || grep -q "^FAIL" "$log"; then
    tail -n 5 "$log" >&2
    echo "FAILED (exit code $code): $*" >&2
    exit 1
  fi
  echo "$(basename "$1") ${*:2}: $want"
}
finish_all() {                      # wait for the background jobs of this group
  local p bad=0
  for p in "$@"; do wait "$p" || bad=1; done
  if [ "$bad" = 1 ]; then echo "A computation for shoes failed, see above." >&2; exit 1; fi
}
altered() {                         # altered file 's/old/new/' output: a changed copy of a program for shoes, compiled
  local dir
  dir=$(mktemp -d "$tmp/alt.XXXXXX")
  cp "$E"/*.h "$E"/*.cpp "$dir"/
  sed -i "$2" "$dir/$1"
  if cmp -s "$dir/$1" "$E/$1"; then echo "The altered program is not altered: $1" >&2; exit 1; fi
  g++ $up -o "$bin/$3" "$dir/$4.cpp"
}
up="-std=c++17 -O2 -w -frounding-math -ffp-contract=off"
near="-std=c++17 -O2 -w -ffp-contract=off"

if command -v g++ > /dev/null; then
  echo "== Shoes with every number of colours: compiling"
  for f in certS certC certZ certM certU cutcond; do g++ $up -o "$bin/$f" "$E/$f.cpp"; done
  g++ $up -o "$bin/driver" "$S/driver.cpp"
  g++ $near -o "$bin/ref_cert" "$S/ref_cert.cpp"
  g++ $near -o "$bin/second_D" "$S/second_D.cpp"
  g++ $near -o "$bin/myZ" audit-every-n-2/myZ.cpp

  echo "== Section 3 (one special colour, n = 2 to 200), Lemma 4, a sample of n for Section 5a (equal ordinary colours)"
  echo "   and Section 6 (no colour of weight 0), the condition in 5a. Three programs at a time."
  ( expect "certS: 199 of 199 done, 0 failed" "$bin/certS" 0 .01 2 200 1
    expect "certC: 7 of 7 done, 0 failed" "$bin/certC" 2 8 1 ) & a=$!
  ( expect "certM: 1 of 1 done, 0 failed" "$bin/certM" .1 1 .26 6.8
    expect "cutcond: 45 of 45 done, 0 failed" "$bin/cutcond" 16 60
    expect "certZ: 59 of 59 done, 0 failed" "$bin/certZ" 2 60 1
    expect "certZ: 11 of 11 done, 0 failed" "$bin/certZ" 100 10100 1000
    expect "certC: 28 of 28 done, 0 failed" "$bin/certC" 60 3000 108 ) & b=$!
  ( expect "certM: 1 of 1 done, 0 failed" "$bin/certM" .018 .1 .45 4.5 ) & c=$!
  finish_all $a $b $c
  echo "== Second program: m = 1 in Section 6, thresholds for small n, and Lemma D"
  expect "ALL OK" "$bin/ref_cert" one
  expect "OK   |S|>=2, n=2..6" "$bin/ref_cert" S 2 6
  expect "ALL OK" "$bin/second_D"
  echo "== Altered statements about shoes"
  echo "Section 5a with a quarter of the allowed curvature, n = 2:"
  altered lemC.h 's/I(8\.0)\*sq(X)/I(2.0)*sq(X)/' badC certC
  must_fail "^FAIL n=2 " "$bin/badC" 2 2 1
  echo "Section 6 with one term of the bound doubled, m = 100 (first program):"
  altered certZ.cpp 's/Ph=E1\[d\]\*c1/Ph=I(2.0)*E1[d]*c1/' badZ certZ
  must_fail "^FAIL m=100 " "$bin/badZ" 100 100 1
  echo "Section 6 with the altered term built into myZ, m = 100:"
  must_fail "^FAIL" "$bin/myZ" 100 100 1
  echo "Section 3, n >= 200, with 0.175 in place of 0.18034:"
  must_fail "^STUCK" "$bin/certS" .175 .005 0 0 1
  if [ "$mode" = full ]; then
    echo "== Shoes, the complete computations, four programs at a time"
    long=$SECONDS
    ( expect "certC: 750 of 750 done, 0 failed" "$bin/certC" 2 3000 4 ) & a=$!
    ( expect "certC: 750 of 750 done, 0 failed" "$bin/certC" 3 3000 4 ) & b=$!
    ( expect "certC: 750 of 750 done, 0 failed" "$bin/certC" 4 3000 4 ) & c=$!
    ( expect "certC: 749 of 749 done, 0 failed" "$bin/certC" 5 3000 4 ) & d=$!
    finish_all $a $b $c $d
    ( expect "certS: 1 of 1 done, 0 failed" "$bin/certS" -200 .005 0 0 1
      expect "certS: 1 of 1 done, 0 failed" "$bin/certS" -2000 .001 0 0 1
      expect "OK   |S|>=2, n=7..80" "$bin/ref_cert" S 7 80 ) & a=$!
    ( expect "certU, parts U0 to U4: 5 of 5 done, 0 failed" "$bin/certU"
      expect "OK   |S|>=2, n=81..140" "$bin/ref_cert" S 81 140 ) & b=$!
    ( "$bin/myZ" 2 10100 > "$tmp/myZ" || exit 1
      cat "$tmp/myZ"
      grep -q "^OK m=2..10100 done 10099 of 10099," "$tmp/myZ" ) & c=$!
    ( expect "ALL OK" "$bin/ref_cert" U
      expect "ALL OK" "$bin/ref_cert" M
      expect "OK   |S|>=2, n=141..200" "$bin/ref_cert" S 141 200 ) & d=$!
    finish_all $a $b $c $d
    echo "   the complete computations for shoes took $((SECONDS-long)) seconds"
    echo "Not run even now: certZ for most m (myZ covers them), and the modes S0, L and Z of the second program. Their stored outputs are in $E/results."
  else
    echo "Not run: certC and certZ for every n, certU, certS for n >= 200, myZ for every m. Use: bash verify.sh full"
  fi
else
  skip "all programs for shoes with every number of colours that need g++. THE COMPUTER PART OF shoes-every-n.md WAS NOT CHECKED."
fi

echo "== Shoes with every number of colours, from the definition"
"$PY" audit-every-n-2/exact.py > "$tmp/exact"
echo "best drawers on a grid of fractions (2 to 5 colours): error, parts, shape"
grep -A1 "sets with" "$tmp/exact" | grep "p(n,x) form" | tee "$tmp/exact.best"
if [ "$(grep -c . "$tmp/exact.best")" -ne 4 ]; then echo "A best drawer on the grid is not of the form p(n,x)." >&2; exit 1; fi
if [ "$sci" = 1 ]; then
  "$PY" $E/shoe_table.py
  "$PY" $S/check_Q2.py
  "$PY" $S/check_hand.py
  if command -v g++ > /dev/null; then
    "$PY" $S/check_def.py "$bin/driver"
    "$PY" $S/check_large.py "$bin/driver"
  fi
  if [ "$mode" = full ]; then "$PY" $S/search.py; fi
else
  skip "shoe_table.py, check_Q2.py, check_hand.py, check_def.py, check_large.py (need numpy, scipy, mpmath)"
fi
if [ "$flint" = 1 ] && [ "$sci" = 1 ]; then
  echo "== Theorem 4 (second route to Conjecture 5) and the constants of the speed"
  "$PY" $E/certD.py
  "$PY" $E/const.py
else
  skip "certD.py, const.py (need python-flint, numpy, scipy, mpmath). THE CONSTANTS IN THEOREM 3 OF shoes-every-n.md WERE NOT CHECKED."
fi

if [ "$skipped" = 1 ]; then
  echo "PASSED WHAT WAS RUN. Some checks were skipped, see above."
elif [ "$mode" = full ]; then
  echo "ALL CHECKS PASSED"
else
  echo "ALL QUICK CHECKS PASSED. The complete computations for shoes were not run. Use: bash verify.sh full"
fi
