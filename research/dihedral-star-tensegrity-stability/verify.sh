#!/usr/bin/env bash
# Usage: bash verify.sh [all|examples|lean]. Needs python3 (standard library only).
# The Lean part needs a built formal-conjectures checkout, see README.md.
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-all}"
case "$mode" in
  all|examples|lean) ;;
  *) echo 'Use all, examples or lean' >&2; exit 2 ;;
esac
if [[ "$mode" != lean ]]; then
  python3 -B checks/check.py
  python3 -B checks/mutate.py
  python3 -B checks/propose.py | cmp - checks/bounds.json
  echo "Certificate file rebuilt, identical."
fi
if [[ "$mode" != examples ]]; then
  bash lean/run.sh --version
  if grep -Enw 'sorry|admit|native_decide|axiom|implemented_by|extern' lean/Star.lean; then
    echo "FAIL: excluded word in lean/Star.lean" >&2
    exit 1
  fi
  report="$(bash lean/run.sh lean/Star.lean)" || { printf '%s\n' "$report"; exit 1; }
  printf '%s\n' "$report"
  for theorem in balance tall; do
    grep -Fxq "'Star.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$report"
  done
fi
echo "ALL REQUESTED CHECKS PASSED ($mode)"
