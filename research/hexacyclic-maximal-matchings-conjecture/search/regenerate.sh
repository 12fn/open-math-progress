#!/usr/bin/env bash
# Generate in a temporary directory here. Compare byte for byte, do not
# change the delivered certificates.
set -eu
cd "$(dirname "$0")"/..
scratch=$(mktemp -d "$PWD"/rerun.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch" PYTHONDONTWRITEBYTECODE=1
root="$PWD"
g++ -std=c++17 -Wall -Wextra -O2 search/build.cpp -o "$scratch/build"
g++ -std=c++17 -Wall -Wextra -O2 search/ranks.cpp -o "$scratch/ranks"
cd "$scratch"
mkdir certificates
python3 "$root/search/witness.py"
python3 "$root/search/matrices.py" > certificates/matrices.txt
./build < certificates/matrices.txt
./ranks < certificates/matrices.txt
python3 "$root/search/runner.py"
diff -r "$root/certificates" certificates
echo 'All generated certificates agree.'
