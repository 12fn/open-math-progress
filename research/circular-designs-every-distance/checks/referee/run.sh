#!/bin/bash
# Compile and run the referee's C++ programs. Run from anywhere.
# Usage: bash checks/referee/run.sh [joins] [ranges] [circle]   (default: joins ranges)
set -eu
cd "$(dirname "$0")/../.."
if [ "$#" -eq 0 ]; then set -- joins ranges; fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for program in "$@"; do
  g++ -std=c++17 -O3 -Wall -Wextra -D_GLIBCXX_ASSERTIONS "checks/referee/$program.cpp" -o "$out/$program"
  "$out/$program"
done
