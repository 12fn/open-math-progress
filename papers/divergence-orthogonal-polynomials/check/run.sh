#!/bin/sh
# The program for Theorem 3 (iii) and the tests for the paper, with planted errors that must be caught.
# Compares the output and the figures with the stored files. Writes nothing in this folder.
# Less than a minute, one process. Needs Python 3.9 or later (standard library only) and a C++ compiler. No network.
# PYTHON and CXX select the programs.
set -u
py=${PYTHON:-python3}
cxx=${CXX:-g++}
fail() { echo "CHECKS FAILED: $1"; exit 1; }
root=$(cd "$(dirname "$0")/.." > /dev/null && pwd) || fail "folder not found"
log="$root/check/logs/check.log"
[ -f "$log" ] || fail "check/logs/check.log is missing"
bin=$(mktemp) || fail "no temporary file"
trap 'rm -f "$bin"' EXIT
"$cxx" -O2 -std=c++11 -o "$bin" "$root/check/gamma_cert.cpp" || fail "gamma_cert.cpp does not compile"
a=$(nice "$bin") || { echo "$a"; fail "the Gamma certificate is not complete"; }
b=$(nice "$bin" planted) || { echo "$b"; fail "a planted false claim was accepted"; }
c=$(nice "$py" -I -B "$root/check/check.py") || { echo "$c"; fail "check.py found an error"; }
new=$(printf '%s\n%s\n%s' "$a" "$b" "$c")
echo "$new"
echo "$new" | diff "$log" - || fail "the output differs from check/logs/check.log"
nice "$py" -I -B "$root/figure/figure.py" check || fail "figure.py found a difference"
echo "ALL CHECKS PASS"
