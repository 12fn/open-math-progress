#!/usr/bin/env bash
# Rerun the submission's Python checks and generation in a disposable copy.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD" XDG_CACHE_HOME="$PWD/.cache"
ulimit -v 1400000
taskset -pc 3 $$ >/dev/null
base=$(cd .. && pwd)
dir=$(mktemp -d "$PWD/repro.XXXXXXXX")
trap 'rm -rf -- "$dir"' EXIT
cp ../{certificates.sha256,check.py,mutate.py,poly.py,search.py,threshold.py} "$dir"
cp -r ../cert "$dir/"
mkdir "$dir/lean"
cp ../lean/emit.py "$dir/lean/"
cd "$dir"
python3 --version
sha256sum --check certificates.sha256
python3 check.py
python3 -O check.py
python3 mutate.py
echo "Regenerating"
python3 search.py
python3 poly.py
python3 threshold.py > cert/starts.txt
sha256sum --check certificates.sha256
python3 lean/emit.py
for f in lean/*.lean; do cmp "$f" "$base/$f"; done
echo "Case files and Negative match."
