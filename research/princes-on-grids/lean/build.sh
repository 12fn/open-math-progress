#!/usr/bin/env bash
# Check the whole proof from clean. FC = a Lean 4.33.1 project with Mathlib already built, for example one made with
# `lake new demo math` and `lake exe cache get`. Nothing is built or changed there. Takes about 15 seconds.
set -euo pipefail
: "${FC:?set FC to a Lean 4.33.1 project with Mathlib built}"
FC=$(cd "$FC" && pwd); cd "$(dirname "$0")"
command -v lean >/dev/null || PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-leanprover/lean4:v4.33.1}
LP=$PWD; for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do LP="$LP:$d"; done; export LEAN_PATH=$LP
rm -f ./*.olean
if grep -nEw 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|Lean\.ofReduceBool' ./*.lean; then echo "forbidden word found" >&2; exit 1; fi
lean --version
for m in Grid Pattern Repairs Check Small Obstructions Princes Restate; do echo "checking $m.lean"; lean -o "$m.olean" "$m.lean"; done
echo "PASS"
