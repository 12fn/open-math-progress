#!/usr/bin/env bash
# Replay the actual submitted sources. Do not regenerate any case files.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" XDG_CACHE_HOME="$PWD/.cache"
export LEAN_NUM_THREADS=2
ulimit -v 8800000
taskset -pc 0,1 $$ >/dev/null
fc=${FC:-$HOME/lean/formal-conjectures}
leanbin=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}
dir=$(mktemp -d "$PWD/replay.XXXXXXXX")
trap 'rm -rf -- "$dir"' EXIT
cp ../lean/*.lean "$dir"
cd "$dir"
export LEAN_PATH="$dir"
for path in "$fc"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$path"
done
"$leanbin" --version
for file in Basic Checker Lower Tools Dense Arith More Prefix Steps Pure Mixed \
  Case{33,34,35,36,44,45,46,47,56,57,58,67,68,69} Negative Threshold Literal Closed; do
    echo "Replaying $file"
    /usr/bin/time -f 'wall %e s, max RSS %M KiB' "$leanbin" -j2 -s 65536 -o "$file.olean" "$file.lean" 2>&1
done
cat > Inspect.lean <<'EOT'
import Closed
open Schur
#print Hit
#print Forces
#print At
#print closed
#check @gaiser
#check @literal
#check @criterion
#check @answer
#check @firstThreshold
#print axioms Schur.gaiser
#print axioms Schur.literal
EOT
"$leanbin" -j2 Inspect.lean
echo "Checking the referee's finite-interval interface"
cp ../Bridge.lean .
"$leanbin" -j2 Bridge.lean
