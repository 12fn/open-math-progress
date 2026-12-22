#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./run.sh --version
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' Nimfa.lean Witness.lean; then
    exit 1
fi
tmp=$(mktemp -d ./test.XXXXXXXX)
trap 'rm -f "$tmp"/{axioms,bad,Mutated.lean} Nimfa.olean; rmdir "$tmp"' EXIT
./run.sh -DwarningAsError=true -o Nimfa.olean Nimfa.lean
./run.sh -DwarningAsError=true Witness.lean | tee "$tmp/axioms"
for decl in hypotheses difference projection integrated no_convergence counterexample unique_endemic specialize refutation; do
    grep -Fqx "'Nimfa.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/axioms"
done
# A false strengthening of the squared-projection consequence. Keep all proofs.
sed -e "/^theorem projection /,/^theorem integrated /s|exp (-(1 + r) \* t) / 2|exp (-(1 + r) * t) / 1|g" Nimfa.lean > "$tmp/Mutated.lean"
if cmp -s Nimfa.lean "$tmp/Mutated.lean"; then exit 1; fi
if ./run.sh "$tmp/Mutated.lean" > "$tmp/bad" 2>&1; then
    echo 'Unexpectedly accepted the strengthened bound'
    exit 1
fi
grep -E 'error: (linarith|tactic .linarith)' "$tmp/bad" || { cat "$tmp/bad"; exit 1; }
echo "PASS Lean mutation rejected"
