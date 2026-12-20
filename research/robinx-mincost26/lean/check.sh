#!/bin/bash
# Run in the project root. No network or lake builds.
set -euo pipefail
export FC="${FC:-$HOME/lean/formal-conjectures}"
if [[ -r "$FC/lean-toolchain" ]]; then cmp "$FC/lean-toolchain" lean/lean-toolchain; fi
mkdir -p .tmp/lean
export TMPDIR="$PWD/.tmp"
out="$TMPDIR/lean"
python3 lean/generate.py > "$out/Data26.lean"
cmp lean/Data26.lean "$out/Data26.lean"
cp lean/Model.lean lean/lean-toolchain "$out/"
cd "$out"
export LEAN_PATH=.
lean --version
lean -j1 -M4096 -o Data26.olean Data26.lean
lean -j1 -M4096 Model.lean | tee result.log
grep -Fq "depends on axioms: [propext, Quot.sound]" result.log
if [[ ${1:-} == --mutate ]]; then
  # Give the first game a self-opponent. Its round no longer covers the teams.
  python3 - <<'PY'
import re
s=open("Data26.lean").read()
a,b=s.split("def witness :")
b,n=re.subn(r"\((\d+), (\d+)\)",r"(\1, \1)",b,1)
if n!=1: raise SystemExit(1)
open("Data26.lean","w").write(a+"def witness :"+b)
PY
  lean -j1 -M4096 -o Data26.olean Data26.lean
  if lean -j1 -M4096 Model.lean >fail.log 2>&1; then
      echo "mutant accepted"; exit 1
  fi
  grep -Fq 'checkSchedule witness = true' fail.log || { cat fail.log; exit 1; }
  echo "Lean rejected the corrupted witness"
fi
