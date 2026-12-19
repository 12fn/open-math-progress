#!/usr/bin/env bash
# Run against the pinned prebuilt libraries, writing only here.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
export TMPDIR="$PWD"
work=$(mktemp -d "$PWD/.lean-check.XXXXXXXX")
cleanup_lean_build() {
    for name in Cycle Fibre; do
        if [[ -f "$work/$name.olean" ]]; then unlink "$work/$name.olean"; fi
    done
    rmdir "$work"
}
trap cleanup_lean_build EXIT
export CHECK_BUILD="$work"
./run.sh --version
./run.sh -o "$work/Cycle.olean" Cycle.lean
./run.sh Count.lean
./run.sh -o "$work/Fibre.olean" Fibre.lean
./run.sh Star.lean
./run.sh Period.lean
