#!/usr/bin/env bash
# Check the whole proof from clean. FC = a Lean 4.33.1 project with Mathlib already built; nothing is built or changed there.
# Takes about 4 minutes on one core and 4.5 GB of memory.
set -euo pipefail
: "${FC:?set FC to a Lean 4.33.1 project with Mathlib built}"
FC=$(cd "$FC" && pwd); cd "$(dirname "$0")"
command -v lean >/dev/null || PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-leanprover/lean4:v4.33.1}
LP=$PWD; for d in "$FC"/.lake/packages/*/.lake/build/lib/lean; do LP="$LP:$d"; done; export LEAN_PATH=$LP
rm -f ./*.olean
if grep -nEw 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|Lean\.ofReduceBool' ./*.lean; then echo "forbidden word found" >&2; exit 1; fi
lean --version
for m in Certificate Packing Single SearchSix TableSix Six Togni Restate; do echo "checking $m.lean"; lean -j1 -o "$m.olean" "$m.lean"; done
echo "PASS"
