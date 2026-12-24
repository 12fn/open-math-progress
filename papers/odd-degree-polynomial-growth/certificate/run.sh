#!/bin/sh
# The certified inequalities of the second proof (see certificate/README.md). About 45 seconds on one core, little memory.
# Usage: sh certificate/run.sh FOLDER, where FOLDER is an existing folder for the compiled programs.
# Needs a C++ compiler (CXX selects it) and Python 3.9 or later (PYTHON selects it). The output is compared with certificate/logs.
# With WRITE=1 the logs are written instead.
set -u
fail() { echo "CERTIFICATE FAILED: $1"; exit 1; }
[ $# -eq 1 ] && [ -d "$1" ] || fail "usage: sh certificate/run.sh FOLDER (an existing folder)"
here=$(cd "$(dirname "$0")" > /dev/null && pwd) || fail "folder not found"
out=$(cd "$1" > /dev/null && pwd) || fail "folder not found"
for name in first_small first_large second; do
    "${CXX:-g++}" -O2 -o "$out/$name" "$here/$name.cpp" || fail "$name does not compile"
    "${CXX:-g++}" -O2 -DG_FACTOR=0.9 -o "$out/$name-planted" "$here/$name.cpp" || fail "$name does not compile"
done
first() {
    echo "Lemma A, first program"
    nice "$out/first_small" a; nice "$out/first_small" b; nice "$out/first_large" 2; nice "$out/first_large" 3
    echo "with a planted error"
    nice "$out/first_small-planted" a; nice "$out/first_large-planted" 2
}
second() {
    echo "Lemma A, second program"
    nice "$out/second" 1 0 0.5 0 1 60; nice "$out/second" 1 0 0.5 1 1.5 60
    nice "$out/second" 2 0.5 0.5 0 1 60; nice "$out/second" 2 0 0 0 1 60 x; nice "$out/second" 2 0.3 0.5 0 1 60
    echo "with a planted error"
    nice "$out/second-planted" 1 0 0.5 0 1 32; nice "$out/second-planted" 2 0.5 0.5 0 1 32
}
exact() { nice "${PYTHON:-python3}" -I -B "$here/exact.py"; }
for part in first second exact; do
    $part > "$out/$part.log" || fail "$part stopped with an error"
    if [ "${WRITE:-}" = 1 ]; then cp "$out/$part.log" "$here/logs/$part.log"; echo "$part: written"
    else diff "$here/logs/$part.log" "$out/$part.log" || fail "$part: the output differs from the log"; echo "$part: output matches"; fi
done
if [ "${WRITE:-}" = 1 ]; then echo "LOGS WRITTEN, NOTHING COMPARED"; else echo "CERTIFICATE AGREES"; fi
