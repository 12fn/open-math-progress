#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
sha256sum -c --quiet input.sha256
stage=$(mktemp -d "$PWD/replay.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp ../{*.py,*.cpp,*.txt} "$stage/"
python3 -B -u "$stage/test.py"
