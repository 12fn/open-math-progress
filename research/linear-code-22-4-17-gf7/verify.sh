#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
source env.sh
flags=(-std=c++17 -O3 -Wall -Wextra -pedantic)
case "${1:-check}" in
  check)
    g++ "${flags[@]}" check.cpp -o build/check
    g++ "${flags[@]}" single.cpp -o build/single
    build/check cert
    build/single <cert/cover
    python3 mutate.py
    ;;
  generate)
    g++ "${flags[@]}" search.cpp -o build/search
    mkdir -p build/replay/cert
    (cd build/replay && ../search)
    python3 witness.py > build/replay/cert/G
    cmp cert/G build/replay/cert/G
    cmp cert/cover build/replay/cert/cover
    cmp cert/lift build/replay/cert/lift
    echo "recreated G, cover and lift byte-for-byte"
    ;;
  lean)
    bash lean/run.sh --version
    bash lean/run.sh -o build/Witness.olean lean/Witness.lean
    bash lean/run.sh lean/Projection.lean
    ;;
  sanitize)
    flags=(-std=c++17 -O2 -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all)
    g++ "${flags[@]}" check.cpp -o build/check-ubsan
    g++ "${flags[@]}" single.cpp -o build/single-ubsan
    build/check-ubsan cert
    build/single-ubsan <cert/cover
    ;;
  *) echo "usage: bash verify.sh [check|generate|lean|sanitize]" >&2; exit 2 ;;
esac
