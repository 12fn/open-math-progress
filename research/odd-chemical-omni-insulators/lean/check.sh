set -eu
ulimit -c 0
bash lean/run.sh lean/Witness.lean
bad=$(mktemp lean/MutantXXXXXX.lean)
log=$(mktemp lean/FailureXXXXXX)
trap 'rm "$bad" "$log"' EXIT
sed 's/\[ \[1, 2, 3\],/[ [0, 2, 3],/' lean/Witness.lean > "$bad"
if bash lean/run.sh "$bad" > "$log" 2>&1; then
  echo 'corrupted Lean witness accepted'
  exit 1
fi
grep -iE 'decide|false' "$log" | head -c 350
grep -qi 'false' "$log"
echo 'Lean negative control passed'
