#!/bin/bash
# Runs the checks, see README.md. With --long it also runs the long orbit proofs.
set -eu
cd "$(dirname "$0")"
PYTHON="${PYTHON:-python3}"
FULL=yes
"$PYTHON" -B checks/check.py
"$PYTHON" -B checks/mutate.py
if "$PYTHON" -c "import sympy" 2> /dev/null; then
  "$PYTHON" -B checks/steady_states.py
else
  echo "STEADY STATES SKIPPED: sympy is missing."; FULL=no
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if ! command -v g++ > /dev/null; then
  echo "ORBITS SKIPPED: g++ is missing."; FULL=no
elif ! g++ -O2 -ffp-contract=off -std=c++20 -o "$tmp/orbit" checks/orbit.cpp 2> "$tmp/errors"; then
  echo "ORBITS SKIPPED: this g++ cannot compile checks/orbit.cpp."; FULL=no
else
  names="round_unstable round_attracting limit"
  if [ "${1:-}" = "--long" ]; then names="$names table1_unstable table1_attracting u37_unstable u37_attracting"; fi
  for n in $names; do
    echo "--- orbit $n"
    "$tmp/orbit" prove "checks/orbits/$n.dat" | tee "$tmp/log"
    if [ "$(tail -n 1 "$tmp/log")" != "PROVED" ]; then echo "FAIL: orbit $n"; exit 1; fi
    case "$n" in *unstable) want="The orbit is UNSTABLE." ;; *) want="The orbit is ATTRACTING" ;; esac
    grep -q "^$want" "$tmp/log" || { echo "FAIL: orbit $n, stability not proved"; exit 1; }
    grep -q "^x5 exceeds .* less than half the period" "$tmp/log" || { echo "FAIL: orbit $n, least period not proved"; exit 1; }
    if [ "$n" = limit ] && ! grep -q "^Driven equations .* so U-I is invertible" "$tmp/log"; then echo "FAIL: driven equations"; exit 1; fi
  done
  if [ "${1:-}" != "--long" ]; then echo "The long orbit proofs were not run. Use --long for them."; fi
fi
if "$PYTHON" -c "import numpy, scipy" 2> /dev/null; then
  "$PYTHON" -B checks/simulate.py
else
  echo "SIMULATION SKIPPED: numpy or scipy is missing."; FULL=no
fi
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."; FULL=no
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."; FULL=no
else
  bash lean/check.sh
fi
if [ "$FULL" = no ]; then
  echo "The checks that ran have passed. Some were SKIPPED, see above."
elif [ "${1:-}" = "--long" ]; then
  echo "ALL CHECKS PASSED"
else
  echo "ALL CHECKS PASSED, apart from the long orbit proofs, which were not run."
fi
