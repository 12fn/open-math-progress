#!/bin/sh
# sh check/run.sh         Theorem 1(b); the lemmas; the main program for K = 1000 and near the critical law; planted errors. About one minute.
# sh check/run.sh full    also the complete computation for K = 102328 with both programs. About three minutes more.
# One process at a time, less than 1 GB of memory, no network. Everything is written to a temporary folder (25 MB for "full").
# Needs Python 3.9 or later and a C++ compiler on x86-64; "full" needs the Python package mpmath. PYTHON and CXX select the programs.
set -u
py=${PYTHON:-python3}
cxx=${CXX:-g++}
here=$(cd "$(dirname "$0")" > /dev/null && pwd) || exit 1
tmp=$(mktemp -d) || exit 1
cd "$tmp" || exit 1
clean() {
  cd / && rm -f "$tmp/facts" "$tmp/pair8" "$tmp/dual" "$tmp/plant" "$tmp/verify" "$tmp/out" "$tmp/values.txt" "$tmp/rects.txt" \
    "$tmp/leaves.bin" "$tmp/pairs.txt" "$tmp/table.txt" "$tmp/low.txt" "$tmp/bad.txt"
  rmdir "$tmp"
}
fail() { echo "CHECKS FAILED: $1"; clean; exit 1; }
command -v "$cxx" > /dev/null || fail "no C++ compiler; set CXX"
python() { nice "$py" -I -B "$@"; }
build() { "$cxx" -O2 -ffp-contract=off "$@" || fail "compiler"; }
dual() { nice ./dual "$@" 2> /dev/null; }

echo "== Theorem 1(b): exact rational arithmetic. This is a proof"
python "$here/law.py" || fail "law.py"

echo "== the lemmas and the critical number, 45 digits. Tests, not proofs"
python "$here/check.py" || fail "check.py"
python "$here/../figure/figure.py" check || fail "figure.py found a difference"

echo "== Lemma 5 for p <= 24, and Lemma 7. Parts of the proof"
build -o facts "$here/facts.cpp"; nice ./facts || fail "facts.cpp"
build -o pair8 "$here/pair8.cpp"; nice ./pair8 || fail "pair8.cpp"

echo "== the main program: its enclosures against values with 45 digits"
build -o dual "$here/dual.cpp"
dual values > values.txt || fail "values"
python "$here/check.py" values values.txt || fail "an enclosure is wrong"

echo "== K = 1000, full range, and K = 102328 near the critical law; every 10th and every 1000th rectangle is tested"
dual 1000 -99 99 10 rects.txt > out || fail "K = 1000"
tail -n 1 out
python "$here/check.py" rects rects.txt || fail "a rectangle is wrong"
dual 102328 -4.62 -4.51 1000 rects.txt > out || fail "K = 102328 near the critical law"
tail -n 1 out
python "$here/check.py" rects rects.txt || fail "a rectangle is wrong"

echo "== K = 102329 must fail near the critical law"
if dual 102329 -4.62 -4.51 > out; then fail "K = 102329 was certified"; fi
tail -n 1 out
grep -q "^FAIL K=102329" out || fail "unexpected end for K = 102329"

echo "== planted errors in the main program (-DPLANT=n). Who notices them?"
plant() { # number, detector, description
  build -DPLANT="$1" -o plant "$here/dual.cpp"
  seen=nobody
  nice ./plant values > values.txt 2> /dev/null
  if ! python "$here/check.py" values values.txt > out 2>&1; then seen=values
  elif ! nice ./plant 1000 -99 99 10 rects.txt > out 2> /dev/null; then seen=program
  elif ! python "$here/check.py" rects rects.txt > out 2>&1; then seen=rectangles
  elif [ "$2" = program ] && ! nice ./plant 102328 -4.62 -4.51 > out 2> /dev/null; then seen=program
  fi
  echo "error $1, noticed by $seen: $3"
  [ "$seen" = "$2" ] || fail "expected: $2"
}
plant 1 values "psi too large by the factor 1 + 1e-8"
plant 2 values "g too small by the factor 1 - 1e-7"
plant 3 values "wrong coefficient in the series of a'"
plant 4 values "k too large by the factor 1 + 1e-6"
plant 5 program "T = 1 + 1/K"
plant 6 values "G'' too small by 0.05"
plant 7 rectangles "only the right end v'' of a rectangle is used"
plant 8 nobody "B at the wrong end in the check of the pairs"
plant 9 values "B* too large by 1 percent"
plant 10 program "T for K + 1 users"
plant 11 values "ln cosh too small by the factor 1/1.000005"
plant 12 values "s phi(s), upper end taken at the wrong ends"
plant 13 values "G'', upper end with -k' at the wrong end"
echo "Error 8 is not noticed. So the word CERTIFIED alone is weak evidence; see Section 7 of the paper."

if [ "${1:-}" = full ]; then
  echo "== K = 102328, full range, main program. This is the main part of the proof of Theorem 1(a)"
  dual 102328 -99 99 list > out || { cat out; fail "K = 102328"; }
  cat out
  grep -q "^CERTIFIED K=102328 for the full range" out || fail "K = 102328"
  proved=$(sed -n 's/^CERTIFIED.* proved \([0-9]*\),.*/\1/p' out)
  echo "== second program, by the AI session that refereed the proof"
  "$py" -I -c "import mpmath" 2> /dev/null || fail "the second program needs mpmath; set PYTHON"
  python "$here/second/table.py" || fail "table.py"
  build -frounding-math -w -o verify "$here/second/verify.cpp"
  nice ./verify 102328 leaves.bin 1 0 > out || { cat out; fail "verify.cpp"; }
  head -n 2 out
  grep -q " tested $proved NOT CONFIRMED 0," out || fail "not all $proved rectangles were confirmed"
  python "$here/second/cover.py" || fail "cover.py: the rectangles do not cover the region"
  python "$here/second/small.py" 102328 > out || { cat out; fail "small.py"; }
  cut -c 1-110 out
  grep -q "^ALL OK" out || fail "small.py"
  echo "== the same list with K = 102329 must be rejected, every 20th rectangle"
  if nice ./verify 102329 leaves.bin 20 0 > out; then fail "the list was accepted for K = 102329"; fi
  head -n 1 out
fi
clean
echo "ALL CHECKS PASS"
