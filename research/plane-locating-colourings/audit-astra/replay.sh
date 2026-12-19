#!/bin/bash
# Optional reproducibility check of the submission, separate from run.sh.
# Uses the already installed toolchain and prebuilt Mathlib only.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
ulimit -v 8000000
copy=$(mktemp -d "$PWD/submission.XXXXXXXX")
trap 'rm -rf -- "$copy"' EXIT
cp -r ../certificates ../lean ../README.md ../{check,small,mutate,audit}.py ../verify.sh ../rank.cpp "$copy/"
(
    cd "$copy"
    ./verify.sh > ../standalone.log
    cmp checks.log ../../checks.log
    export FC="${FC:-$HOME/lean/formal-conjectures}"
    toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin"
    test -x "$toolchain/lean"
    export PATH="$toolchain:$PATH"
    sed -i 's/11600000/8000000/;s/-j1/-j1 -s32768/' lean/run
    ./lean/build.sh > ../kernel.log 2>&1
    cmp lean/build.log ../kernel.log
    for f in lean/Q*.lean; do cmp "$f" "../../$f"; done
    # Boundary cases of the supplied interfaces, outside submitted inputs.
    sed '1s/1$/0/' certificates/7.txt > zero-prime.txt
    if python3 check.py zero-prime.txt 2>err; then exit 1; fi
    grep '^ValueError: bad field header' err
    echo '79 3 0 0 0' | ./rank
)
