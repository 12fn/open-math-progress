#!/bin/sh
# Checks the computer part of the proof (all 320 certificates), the constants of the hand part, and some direct tests, and
# compares the output, the tables and the figure with the stored files. Writes nothing in this folder. About 75 seconds, one
# process at a time, little memory. No network. Needs Python 3.9 or later (standard library only) and a C++ compiler for a
# 64-bit machine (g++ or clang++). PYTHON and CXX select the programs.
set -u
py=${PYTHON:-python3}
cxx=${CXX:-g++}
tmp=
clean() { [ -z "$tmp" ] || { rm -f "$tmp/cert" "$tmp/claims" "$tmp/out"; rmdir "$tmp"; }; }
fail() { echo "CHECKS FAILED: $1"; exit 1; }
trap clean EXIT
trap 'echo "CHECKS FAILED: interrupted"; exit 1' HUP INT TERM
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
here="$root/check"
tmp=$(mktemp -d) || fail "no temporary folder"
compile() { "$cxx" -std=c++11 -O2 -o "$tmp/$1" "$here/$1.cpp" || fail "$1.cpp cannot be compiled"; }
# run NAME LAST COMMAND...: the command must succeed, end with the line LAST and print exactly check/logs/NAME.log
run() {
  name=$1; last=$2; shift 2
  [ -f "$here/logs/$name.log" ] || fail "check/logs/$name.log is missing"
  nice "$@" > "$tmp/out" 2>&1 || { tail -n 5 "$tmp/out"; fail "$name: a test failed"; }
  [ "$(tail -n 1 "$tmp/out")" = "$last" ] || { tail -n 5 "$tmp/out"; fail "$name: the last line is not the expected one"; }
  diff "$here/logs/$name.log" "$tmp/out" > /dev/null || fail "$name: the output differs from check/logs/$name.log"
  echo "$name: $last"
}
compile cert
compile claims
run constants "all 34 constants and 7 comparisons are right" "$py" -I -B "$here/constants.py"
nice "$py" -I -B "$here/constants.py" tex > "$tmp/out" || fail "constants.py tex stopped with an error"
diff "$root/paper/constants.tex" "$tmp/out" > /dev/null || fail "paper/constants.tex differs from the constants that were checked"
run small "ALL SMALL TESTS PASS" "$py" -I -B "$here/small.py" "$tmp/cert" "$tmp/claims"
nice "$py" -I -B "$root/figure/figure.py" check || fail "the figure differs"
echo "certificates for N = 2, 4, ..., 640 (about one minute)"
run certificates "320 of 320 certificates are good" "$py" -I -B "$here/certify.py" "$tmp/cert"
echo "ALL CHECKS PASS"
