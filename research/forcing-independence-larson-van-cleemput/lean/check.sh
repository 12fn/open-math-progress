#!/usr/bin/env bash
# Build project sources, audit proof dependencies, then try false finite tables.
set -euo pipefail
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}"
test -d "$FC/.lake/packages/mathlib/.lake/build/lib/lean"
cmp lean-toolchain "$FC/lean-toolchain"
./run.sh --version
tempdir="$(mktemp -d ./test.XXXXXXXX)"
trap 'rm -rf -- "$tempdir"' EXIT
export TMPDIR="$PWD/$tempdir"
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' Base.lean Ten.lean Bound.lean Family.lean Audit.lean; then
    echo "Forbidden declaration or tactic" >&2
    exit 1
fi
for module in Base Ten Bound Family; do
    echo "Checking $module"
    ./run.sh -DwarningAsError=true -o "$module.olean" "$module.lean"
done
./run.sh -DwarningAsError=true Audit.lean | tee "$tempdir/audit"
python3 - "$tempdir/audit" <<'PY'
from pathlib import Path
import re, sys
expected = set(re.findall(r"^#print axioms (\S+)",Path("Audit.lean").read_text(),re.M))
found = set()
for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",Path(sys.argv[1]).read_text()):
    extra = set(deps.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        sys.exit(f"Unexpected dependencies for {name}: {extra}")
    found.add(name)
if not expected or expected != found:
    sys.exit("Incomplete audit")
print("PASS axiom audit")
PY
# Break the replacement for vertex 2, then change the blocked pair to an edge.
for mutation in alt pair; do
    if [[ $mutation == alt ]]; then
        sed 's/!\[1,0,0,4,3,6,5,9,9,8\]/![1,0,7,4,3,6,5,9,9,8]/' Ten.lean > "$tempdir/Bad.lean"
    else
        sed 's/def pair : Finset V := {2,7}/def pair : Finset V := {2,3}/' Ten.lean > "$tempdir/Bad.lean"
    fi
    if ./run.sh "$tempdir/Bad.lean" > "$tempdir/log" 2>&1; then
        echo "Unexpected acceptance of $mutation" >&2
        exit 1
    fi
    if ! grep -Fq 'decide' "$tempdir/log" || ! grep -Fiq 'false' "$tempdir/log"; then
        cat "$tempdir/log" >&2
        exit 1
    fi
    echo "REJECT Lean $mutation mutation (false finite check)"
done
