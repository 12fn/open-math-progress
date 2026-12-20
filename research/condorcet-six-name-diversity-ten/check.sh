#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != --inside ]]; then
    exec bash scoped.sh bash check.sh --inside "$@"
fi
shift
export PYTHONDONTWRITEBYTECODE=1
ulimit -f 4800
mode=${1:-main}
case $mode in
    main|all|lean|cross) ;;
    *) echo 'usage: bash check.sh [all|lean|cross]' >&2; exit 1 ;;
esac
flags=(-std=c++17 -O3 -march=native -Wall -Wextra -pedantic)
if [[ $mode == main || $mode == all ]]; then
    python3 check_lower.py cert
    g++ "${flags[@]}" enumerate.cpp -o work/enumerate
    work/enumerate base/cert/six.txt > work/systems.txt
    cmp cert/systems.txt work/systems.txt
    g++ "${flags[@]}" verify.cpp -o work/verify
    work/verify cert
    python3 classify.py cert
    python3 regenerate.py
    for name in extensions rules orders core; do
        cmp "cert/$name.txt" "work/$name.txt"
    done
    echo 'PASS certificate regeneration'
    python3 negative.py
fi
if [[ $mode == cross || $mode == all ]]; then
    g++ "${flags[@]}" base/check_upper.cpp -o work/base_upper
    work/base_upper base/cert
    sed '/^int main(/,$d' base/search.cpp > work/join.cpp
    cat join_main.cpp >> work/join.cpp
    g++ "${flags[@]}" work/join.cpp -o work/join
    work/join < base/cert/six.txt > work/join.txt
    cmp work/join.txt cert/systems.txt
    echo 'PASS base upper bounds and independent deletion joins'
fi
if [[ $mode == lean || $mode == all ]]; then
    mkdir -p work/lean
    python3 lean/encode.py > work/Ten.lean
    cmp lean/Ten.lean work/Ten.lean
    bash lean/run --version
    for name in Majority Upper Finite Lower; do
        bash lean/run -o "work/lean/$name.olean" "base/lean/$name.lean"
    done
    bash lean/run -o work/lean/Blocks.olean lean/Blocks.lean
    bash lean/run lean/Ten.lean
    echo 'PASS Lean'
fi
echo "PASS $mode"
