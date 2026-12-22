#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
export PYTHONDONTWRITEBYTECODE=1
py=${PYTHON:-python3}
cxx=${CXX:-g++}
"$py" -c 'import sys; assert __debug__ and sys.version_info >= (3,10)'
"$py" checks/bypass.py
"$py" checks/period.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(
  cd "$work"
  for f in two_types generate check; do
    "$cxx" -std=c++17 -O3 -Wall -Wextra "$root/checks/$f.cpp" -o "$f"
  done
  ./two_types
  ./generate > companion.cert
  ./check companion.cert
  "$py" "$root/checks/mutate.py"
)
if "$py" -c 'import numpy' 2>/dev/null; then
  "$py" audit-opus/pot.py
else
  echo 'SKIP referee potential comparison (NumPy missing)'
fi
bash lean/check.sh
