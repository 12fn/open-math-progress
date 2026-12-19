#!/usr/bin/env bash
# Re-run the submitted checks without ever writing in the submitted directories.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2
ulimit -c 0
export FC="${FC:-$HOME/lean/formal-conjectures}"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
[[ -x "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" ]]
export HOME="$PWD"
scratch=$(mktemp -d "$PWD/replay-XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/lean" "$scratch/certificates"
cp ../lean/{*.lean,run,check.sh} "$scratch/lean/"
cp ../certificates/rows.csv "$scratch/certificates/"
cp ../{mutate,check,paper_check,search}.py "$scratch/"
cp Bind.lean "$scratch/lean/"
(
  cd ..
  sha256sum README.md proof.md *.py certificates/rows.csv lean/{*.lean,run,check.sh,faithfulness.md}
) > inputs.sha256
cd "$scratch"
python3 -I -B check.py certificates/rows.csv
python3 -I -B paper_check.py certificates/rows.csv
python3 -I -B mutate.py
python3 -I -B search.py | cmp certificates/rows.csv -
echo 'Search reproduced CSV exactly'
cd lean
./check.sh
head -5 .build/Bad.log
./run -o .build/Bind.olean Bind.lean | tee .build/Bind.log
for row in {1..9}; do
    grep -Fqx "'Audit.check$row' depends on axioms: [propext, Classical.choice, Quot.sound]" .build/Bind.log
done
export LEAN_PATH=.build
for path in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
for m in Base Calculus Theta Gauss Product Extract Series Main Bind; do
    leanchecker -v "$m"
done
echo 'Local Lean module replay complete'
