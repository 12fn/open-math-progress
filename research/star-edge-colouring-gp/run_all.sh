#!/bin/bash
# Re-runs the checks and stops at the first failure.
#   ./run_all.sh            checkers for k = 1..30 (no Lean needed)
#   FC=DIR ./run_all.sh     the same, then Lean for the k listed in LEAN_KS (DIR: a Lean 4.33.1 + Mathlib project)
# Options (environment): JOBS parallel checkers (default 4); LEAN_KS e.g. "1 2 3" (default 1..12; "all" = 1..30, about 9 h, 30 GB);
# REF=1 also runs the first referee's checker on every k, which is slower.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
export HERE TMP PYTHONDONTWRITEBYTECODE=1; JOBS=${JOBS:-4}; KS=$(seq 1 30)
for k in $KS; do [ -f "$HERE/cert/cert_k$k.json" ] || { echo "MISSING cert_k$k.json"; exit 1; }; done
gcc -O2 -o "$TMP/check2" "$HERE/comp/check2.c"

echo "== forbidden-token scan"
if grep -nE '\b(sorry|admit|native_decide|implemented_by|extern)\b|^[[:space:]]*axiom\b' "$HERE"/lean/*.lean | grep -v 'No .sorry., no .native_decide.'; then echo "FORBIDDEN TOKEN"; exit 1; fi

echo "== checkers 1 (Python) and 2 (C), k = 1..30"
check() { set -euo pipefail; cd "$HERE/comp"
  python3 check1.py ../cert/cert_k$1.json 600 | tee "$TMP/a$1"; python3 export_txt.py ../cert/cert_k$1.json | "$TMP/check2" 4000 | tee "$TMP/b$1"
  grep -q "^check1 k=$1 .*: OK$" "$TMP/a$1" && grep -q "^check2 k=$1 .*: OK$" "$TMP/b$1"; }
export -f check; printf '%s\n' $KS | xargs -P"$JOBS" -I{} bash -c 'check {} || { echo "FAILED k={}"; exit 255; }'

echo "== mutation tests, k = 1, 2, 3 (the two checkers must agree on every mutant)"
(cd "$HERE/comp"; cp "$TMP/check2" ./check2; trap 'rm -f check2' EXIT; for k in 1 2 3; do python3 mutate.py ../cert/cert_k$k.json; done)

if [ "${REF:-0}" = 1 ]; then echo "== referee checker"; (cd "$HERE/audit"; bash runall.sh | tee "$TMP/ref"; [ "$(grep -c ': OK$' "$TMP/ref")" = 30 ]); fi

if [ -z "${FC:-}" ]; then echo "PASS: certificates k = 1..30. Lean SKIPPED (FC is not set)."; exit 0; fi
echo "== Lean"
command -v lake >/dev/null || PATH="$HOME/.elan/bin:$PATH"
LEAN_KS=${LEAN_KS:-$(seq 1 12)}; [ "$LEAN_KS" != all ] || LEAN_KS=$KS
mkdir -p "$TMP/olean" "$TMP/gen/comp" "$TMP/gen/lean"; cp "$HERE/comp/gen_lean.py" "$TMP/gen/comp/"; cd "$FC"
lake env lean --root="$HERE/lean" "$HERE/lean/StarGP.lean" -o "$TMP/olean/StarGP.olean"
run() { lake env bash -c "LEAN_PATH=$TMP/olean:\$LEAN_PATH lean $HERE/lean/$1.lean"; }
run Sanity
for k in $LEAN_KS; do
  python3 "$TMP/gen/comp/gen_lean.py" "$HERE/cert/cert_k$k.json"; cmp "$TMP/gen/lean/CertK$k.lean" "$HERE/lean/CertK$k.lean"
  run CertK$k | tee "$TMP/l$k"
  [ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$TMP/l$k")" = 2 ] || { echo "FAILED Lean k=$k"; exit 1; }
done
echo "PASS: certificates k = 1..30; Lean for k =" $LEAN_KS
