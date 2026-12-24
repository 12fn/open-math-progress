#!/bin/sh
# The second, older program for the certificates: another choice of V and q, floating-point numbers with directed rounding.
# About 50 seconds. Needs g++ on an x86 machine. Writes nothing in this folder. CXX selects the compiler.
set -u
prog=
fail() { echo "CHECKS FAILED: $1"; [ -z "$prog" ] || rm -f "$prog"; exit 1; }
here=$(cd "$(dirname "$0")" > /dev/null && pwd) || fail "folder not found"
prog=$(mktemp) || fail "no temporary file"
"${CXX:-g++}" -O2 -frounding-math -o "$prog" "$here/second.cpp" || fail "second.cpp cannot be compiled"
out=$(nice "$prog" 2 640 v) || { echo "$out" | grep -v " OK "; fail "a certificate was not confirmed"; }
echo "$out" | diff "$here/logs/second.log" - > /dev/null || fail "the output differs from check/logs/second.log"
echo "$out" | tail -n 1
rm -f "$prog"
echo "SECOND CHECK PASSES"
