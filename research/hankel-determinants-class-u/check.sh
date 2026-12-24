#!/bin/sh
# Rerun the checks in a temporary folder, one process and one thread.
# "sh check.sh" takes less than a minute and needs only Python 3.9 or later.
# PYTHON chooses the interpreter. The Lean proof is checked separately, see lean/README.md.
set -u
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1
fail() { echo "CHECKS FAILED: $1"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd) || fail "folder not found"
tmp=$(mktemp -d) || fail "no temporary folder"
page=whole-class-n3.md
trap 'cd /; rm -f "$tmp/check.py" "$tmp/check_n3.py" "$tmp/check_43.py" "$tmp/$page" "$tmp/new.out"; rmdir "$tmp"' EXIT
for f in check.py check.out check_n3.py check_n3.out check_43.py check_43.out "$page"; do [ -f "$here/$f" ] || fail "$f is missing"; done
cp "$here/check.py" "$here/check_n3.py" "$here/check_43.py" "$here/$page" "$tmp" || fail "the programs cannot be copied"
cd "$tmp" || fail "no temporary folder"
for p in check check_n3 check_43; do
  nice "$py" -I -B "$p.py" > new.out || { cat new.out; fail "$p.py stopped with an error"; }
  diff "$here/$p.out" new.out || fail "the output differs from $p.out"
  echo "$p.py agrees"
done
echo "CHECKS PASS"
