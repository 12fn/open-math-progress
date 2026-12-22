#!/bin/bash
# Run every check of this page. Python 3 (standard library) is required.
# g++ is needed for the range check and Lean for the Lean files. If one is
# missing, the script says so and does not count that step as passed.
# Option: --circles also builds the two complete circles (about 1 GB of memory).
set -eu
cd "$(dirname "$0")"
circles=no
for option in "$@"; do
  case "$option" in
    --circles) circles=yes ;;
    *) echo "Unknown option: $option"; exit 2 ;;
  esac
done
missing=""
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "== Finite data for three distances"
python3 -B checks/three_distances.py
echo "== Join parameters"
python3 -B checks/join_parameters.py
echo "== Prime-power orders"
python3 -B checks/prime_powers.py
echo "== Lean data file"
python3 -B checks/make_lean.py > "$tmp/AttachmentData.lean"
cmp "$tmp/AttachmentData.lean" lean/AttachmentData.lean
echo "lean/AttachmentData.lean is what checks/make_lean.py writes."

echo "== Range check for three distances"
if command -v g++ > /dev/null; then
  if [ "$circles" = yes ]; then bash checks/referee/run.sh joins ranges circle
  else bash checks/referee/run.sh joins ranges; fi
else
  echo "RANGE CHECK SKIPPED: g++ was not found."
  missing="$missing The range check from 1,700,000 to 8,000,000 was NOT run."
fi

echo "== Lean"
FC="${FC:-$HOME/lean/formal-conjectures}"
export FC
if ! command -v lean > /dev/null; then
  echo "LEAN SKIPPED: lean is not on the path."
  missing="$missing The Lean files were NOT checked."
elif [ ! -e "$FC/lean-toolchain" ]; then
  echo "LEAN SKIPPED: no formal-conjectures checkout was found. Set FC to its place."
  missing="$missing The Lean files were NOT checked."
else
  bash lean/check.sh
fi

if [ -z "$missing" ]; then echo "ALL CHECKS PASSED"
else echo "THE STEPS THAT RAN PASSED.$missing"; fi
