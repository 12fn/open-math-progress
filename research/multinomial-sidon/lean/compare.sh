#!/bin/bash
# Regenerate in a temporary directory, then compare against shipped files.
set -eu
cd "$(dirname "$0")"/..
tmp=$(mktemp -d ./compare-XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/lean"
ln -s "$PWD/certs" "$tmp/certs"
(cd "$tmp"; python3 ../lean/emit.py; python3 ../lean/emit_upper.py)
for file in lean/Order*.lean lean/Test*.lean; do
    cmp "$file" "$tmp/$file"
done
echo "Lean data agree with certificates"
