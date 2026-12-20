#!/usr/bin/env bash
# Rebuild every local module, using only the existing dependency oleans in FC.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p tmp
export TMPDIR="$PWD/tmp" FC=${FC:-"$HOME/lean/formal-conjectures"}
cmp "$FC/lean-toolchain" lean/lean-toolchain
lean/run --version
transcription=$(mktemp -d)
trap 'rm -rf "$transcription"' EXIT
mkdir -p "$transcription/lean"
ln -s "$PWD/cert" "$transcription/cert"
root=$PWD
(
  cd "$transcription"
  python3 "$root/lean/emit.py" 6
  python3 "$root/lean/emit.py" 7
  python3 "$root/lean/codes.py"
)
for file in Dag6 Dag7 Witnesses Result; do
  cmp "lean/$file.lean" "$transcription/lean/$file.lean"
done
for file in Model Branch Linear Code Singleton Upper Lower Witnesses Dag6 Dag7 Result; do
  echo "Checking $file"
  lean/run -o "$file.olean" "$file.lean" | tee "$transcription/$file.log"
done
grep -Fq "'OOC.twelve' depends on axioms: [propext, Classical.choice, Quot.sound]" "$transcription/Result.log"
python3 -B check/lean_mutate.py
