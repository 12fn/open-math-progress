#!/bin/bash
# Check every Lean file of this page. FC must point to a formal-conjectures
# checkout with a built Mathlib. Compiled files go to a temporary directory.
set -eu
cd "$(dirname "$0")"
export FC="${FC:-$HOME/lean/formal-conjectures}"
export ELAN_TOOLCHAIN="$(cat "$FC/lean-toolchain")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mathlib=$(printf '%s:' "$FC"/.lake/packages/*/.lake/build/lib/lean)
lean --version

check() {  # file, then lean options
  local file="$1"; shift
  if ! lean "$@" "$file.lean" > "$tmp/out" 2>&1; then
    head -c 4000 "$tmp/out"; echo "FAIL: Lean reports an error in $file.lean"; exit 1
  fi
  if grep -q "sorry" "$tmp/out"; then echo "FAIL: sorry is used in $file.lean"; exit 1; fi
  tr '\n' ' ' < "$tmp/out" | sed 's/  */ /g' | grep -oE "'[^']+' (does not depend on any axioms|depends on axioms: \[[^]]*\])" \
    | sed "s/^'[A-Za-z0-9_]*\./'/" >> "$tmp/axioms" || true
}

for file in Allocation Connected Counting Cuts Plane Routing; do
  LEAN_PATH="$mathlib" check "$file" -DwarningAsError=true -j2 -M3800
  echo "$file.lean compiles."
done
check Balance -j1 -M2000 -o "$tmp/Balance.olean"
LEAN_PATH="$tmp" check AttachmentData -j1 -M2500 -s65536
echo "AttachmentData.lean compiles."

# Every theorem below must appear, and only the three standard axioms may occur.
if grep -vE "does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" "$tmp/axioms"; then
  echo "FAIL: unexpected axiom"; exit 1
fi
want=$(cat Allocation.lean Connected.lean Counting.lean Cuts.lean Plane.lean Routing.lean AttachmentData.lean \
  | grep -E '^#print axioms ' | sed 's/.* //' | sort)
have=$(sed "s/^'\([^']*\)'.*/\1/" "$tmp/axioms" | sort)
if [ "$want" != "$have" ]; then echo "FAIL: the axiom report is incomplete"; exit 1; fi
free=$(grep -c "does not depend" "$tmp/axioms")
echo "PASS. $(echo "$have" | wc -l) theorems reported, $free of them without axioms, the others with standard axioms only."
