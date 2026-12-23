#!/bin/sh
# Rerun the checks in a temporary copy, one process and one thread at a time.
# "sh check.sh" takes a few seconds and needs only Python 3.9 or later.
# PYTHON chooses the interpreter.
set -u
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
trap 'rm -rf "$tmp"' EXIT
for f in check_certificates.py check_certificates.out check_examples.py check_examples.out PROOF.md; do
  cp "$here/$f" "$tmp" || fail "$f is missing"
done
cp -r "$here/certificates" "$tmp" || fail "the folder certificates is missing"
cd "$tmp" || fail "no temporary folder"
for name in check_certificates check_examples; do
  nice "$py" -I -B "$name.py" > new.out 2>&1 || { cat new.out; fail "$name.py stopped with an error"; }
  diff "$name.out" new.out || fail "the output of $name.py differs from $name.out"
  echo "$name.py agrees"
done
echo "CHECKS PASS"
