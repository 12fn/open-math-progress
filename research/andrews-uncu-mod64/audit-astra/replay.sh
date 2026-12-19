#!/usr/bin/env bash
# Run the supplied checks on disposable copies and compare regeneration.
set -euo pipefail
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}"
export PATH="$HOME/.elan/toolchains/$(sed 's|/|--|g;s|:|---|g' "$FC/lean-toolchain")/bin:$PATH"
[[ -x "${PATH%%:*}/lean" ]] || { echo "Missing local Lean toolchain" >&2; exit 1; }
work=$(mktemp -d "$PWD"/replay-XXXXXX)
trap 'rm -rf -- "$work"' EXIT
export HOME="$work" TMPDIR="$work" PYTHONDONTWRITEBYTECODE=1
mkdir "$work/lean"
cp ../lean/{*.lean,verify,run} "$work/lean/"
cp -r ../checks ../verify.sh "$work/"
cd "$work"
./verify.sh | tee verification.out
for name in AndrewsUncu.{read_correct,finite_check,box,vanish,conjecture_6_{1,2,3},lift_congruence,rowBound_of_expansion,from_exactBound,all_three} Literal.{counts,counterexamples,literal_card,literal_6_{1,2,3}_false}; do
    grep -Fq "'$name' " verification.out
done
echo 'All 17 expected declarations reported'
python3 -B checks/generate.py
python3 -B checks/make_literal.py
sha256sum -c checks/digests.txt
for f in small.txt large.bin literal.txt; do
    cmp "checks/$f" "../../checks/$f"
    echo "$f matches original after regeneration"
done
