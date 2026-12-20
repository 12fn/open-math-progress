#!/bin/bash
# Supplemental offline Lean replay with a smaller import closure.
# Needs an already-built Mathlib project. Avoid both Lake and elan launchers.
set -euo pipefail
cd -- "$(dirname -- "$0")"
ulimit -c 0
ulimit -v 7800000
FC=${FC:-"$HOME/lean/formal-conjectures"}
bin=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"}
test -x "$bin"
test -f "$FC/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/ZMod/Basic.olean"
tmp=$(mktemp -d "$PWD/.lean.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp" HOME="$tmp" XDG_CACHE_HOME="$tmp/cache" LEAN_PATH="$tmp"
export LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
for pkg in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$pkg"
done
args=(-j1 -s16384 -DElab.async=false)
"$bin" --version
sed '/^import Mathlib$/r minimal-imports
     /^import Mathlib$/d' ../lean/StarGP.lean > "$tmp/StarGP.lean"
echo 'StarGP.lean with import Mathlib replaced by'
cat minimal-imports
"$bin" "${args[@]}" --root="$tmp" "$tmp/StarGP.lean" -o "$tmp/StarGP.olean"
cat > "$tmp/Checks.lean" <<'EOF'
import StarGP
#print axioms StarGP.star_of_good
#print axioms StarGP.Good0.congr
#print axioms StarGP.small_ok
#print axioms StarGP.glue_window
#print axioms StarGP.glue_ok
EOF
"$bin" "${args[@]}" --root="$tmp" "$tmp/Checks.lean"
echo "Checking audit supplement for the order decomposition"
"$bin" "${args[@]}" --root=. Assembly.lean
for t in Sanity CertK1 CertK2; do
    echo "Replaying $t.lean"
    "$bin" "${args[@]}" --root=../lean "../lean/$t.lean"
done
echo "PASS generic proof, audit supplement, Sanity and k=1,2 under reduced imports"
