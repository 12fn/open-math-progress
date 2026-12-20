#!/bin/bash
# TemporaryDirectory(dir=cwd) in the submitted code. Recreate that cwd locally.
set -eu
cd "$(dirname "$0")"
export TMPDIR=$PWD
export PYTHONDONTWRITEBYTECODE=1
root=$(mktemp -d "$PWD/replay.XXXXXX")
trap 'rm -rf -- "$root"' EXIT
mkdir "$root/grind3"
ln -s "$PWD/../../grind2" "$root/grind2"
ln -s "$PWD"/../*.{cpp,txt,py} "$root/grind3/"
cd "$root/grind3"
run() { date -u; echo "python3 -B $*"; time python3 -B "$@"; }
case ${1:-all} in
 bands|all) run verify_bands.py 38 41 "${2:-4}"; run verify_bands.py 42 52 "${2:-4}";;
esac
case ${1:-all} in
 rest|all) run verify_constants.py; run test.py; run verify_mixed.py; for e in 11 12; do run verify_powers.py "$e"; run verify_affine.py "$e"; done;;
esac
date -u
