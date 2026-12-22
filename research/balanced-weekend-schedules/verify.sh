#!/bin/bash
# Runs the checks. The search needs a C++ compiler and the last step needs Lean, see README.md.
set -eu
cd "$(dirname "$0")"
skipped=""
python3 -B checks/check.py
python3 -B checks/mutate.py
python3 -B checks/replay.py
python3 -B checks/small_sizes.py
if command -v "${CXX:-g++}" > /dev/null; then
  bash checks/search.sh
else
  echo "SEARCH SKIPPED: no C++ compiler found."; skipped="$skipped search"
fi
export FC="${FC:-$HOME/lean/formal-conjectures}"
if ! command -v lean > /dev/null && [ ! -x "$HOME/.elan/bin/lean" ]; then
  echo "LEAN SKIPPED: lean not found."; skipped="$skipped Lean"
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout found. Set FC to its place."; skipped="$skipped Lean"
else
  bash lean/check.sh
fi
if [ -z "$skipped" ]; then echo "ALL CHECKS PASSED"; else echo "THE OTHER CHECKS PASSED. Not checked:$skipped."; fi
