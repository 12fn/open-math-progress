#!/usr/bin/env bash
# Runs the checks from this folder, without network. "bash verify.sh full" adds the long searches. See README.md.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=
PY="${PYTHON:-python3}"
mode="${1:-quick}"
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

if [ "$skipped" = 1 ]; then
  echo "PASSED WHAT WAS RUN. Some checks were skipped, see above."
else
  echo "ALL CHECKS PASSED"
fi
