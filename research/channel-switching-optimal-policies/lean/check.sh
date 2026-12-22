#!/bin/bash
# Compiles Channel.lean with the referee's restatement appended, checks the axioms,
# then requires that a file with a wrong gain is rejected.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cat Channel.lean ../audit-opus/restate_tail.lean > "$tmp/Full.lean"
out=$(bash run.sh "$tmp/Full.lean" 2>&1) || { echo "$out"; echo "FAIL: Lean rejected the proof"; exit 1; }
echo "$out"
if grep -qw -e sorry -e admit -e native_decide -e axiom Channel.lean; then echo "FAIL: forbidden keyword"; exit 1; fi
good=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' <<< "$out")
all=$(grep -c '^#print axioms' Channel.lean)
if [ "$good" != "$all" ] || [ "$all" != 17 ]; then echo "FAIL: axiom reports"; exit 1; fi
echo "PASS: Channel.lean and the restatement compile, 17 axiom reports are standard"

old='def gain (a r k : ℝ) := a+2*(1-a)*r*k'
[ "$(grep -cF "$old" Channel.lean)" = 1 ] || { echo "FAIL: gain definition not found"; exit 1; }
sed 's/^def gain (a r k : ℝ) := a+2\*/def gain (a r k : ℝ) := a+3*/' Channel.lean > "$tmp/Altered.lean"
if cmp -s Channel.lean "$tmp/Altered.lean"; then echo "FAIL: nothing was altered"; exit 1; fi
if out=$(bash run.sh "$tmp/Altered.lean" 2>&1); then echo "FAIL: altered gain accepted"; exit 1; fi
grep -q 'unsolved goals' <<< "$out" || { echo "$out"; echo "FAIL: rejected for another reason"; exit 1; }
echo "PASS: Lean rejects an altered gain"
