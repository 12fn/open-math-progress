#!/bin/bash
# Compiles the Lean files one at a time, in order, and checks the axioms of the two main theorems.
# Needs Lean 4.33.1 and a Lake project with a built Mathlib: set FC to its folder.
# Takes about 5 to 15 minutes. Compiled files go to a temporary folder, which is removed at the end.
# Optional memory limit through systemd, for example MEM=3G.
# "bash run.sh A" compiles only LorenzStable.lean (Theorem A), in about a minute.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
H=$(cd "$(dirname "$0")" && pwd); P=${FC:-$HOME/lean/formal-conjectures}
command -v lake > /dev/null || { echo "LEAN SKIPPED: lake is not on the path."; exit 0; }
[ -e "$P/lean-toolchain" ] || { echo "LEAN SKIPPED: no Lean project found. Set FC to its folder."; exit 0; }
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' "$H"/*.lean; then
  echo "A Lean file uses a forbidden word."; exit 1
fi
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
CAP=()
[ -z "${MEM:-}" ] || CAP=(systemd-run --user --scope -q -p "MemoryMax=$MEM" -p MemorySwapMax=0)
cd "$P" || exit 1
LP=$(lake env printenv LEAN_PATH) || { echo "FAILED: lake env"; exit 1; }
files="LorenzStable"
[ "${1:-}" = A ] || files="LorenzStable LorenzL LorenzQ LorenzP0 Lorenz_fH Lorenz_fD Lorenz_fS Lorenz_fP Sp_k1 Sp_g1 Sp_g2 Sp_cA Sp_cB Sp_cC Sp_lin Sp_fin Sp_k3 LorenzR LorenzH"
for m in $files; do
  s=$(date +%s)
  "${CAP[@]}" lake env env "LEAN_PATH=$LP:$B" lean -j1 -DElab.async=false -R "$H" -o "$B/$m.olean" "$H/$m.lean" > "$B/$m.log" 2>&1
  c=$?; grep -vE 'warning|linter|^ |^$' "$B/$m.log" | cut -c1-600 | head -20
  echo "$m: exit $c, $(( $(date +%s)-s )) s"
  [ $c -eq 0 ] && [ -s "$B/$m.olean" ] || { echo "FAILED at $m"; exit 1; }
done
ax='depends on axioms: [propext, Classical.choice, Quot.sound]'
grep -qxF "'LorenzMean.isGreatest_mean_x2z' $ax" "$B/LorenzStable.log" || { echo "FAILED: unexpected axioms, Theorem A"; exit 1; }
if [ "${1:-}" = A ]; then echo "LorenzStable.lean COMPILED, only the three standard axioms. The files for Theorem B were not compiled."; exit 0; fi
grep -qxF "'LorenzMean.isGreatest_mean_x2z_hopf' $ax" "$B/LorenzH.log" || { echo "FAILED: unexpected axioms, Theorem B"; exit 1; }
echo "ALL LEAN FILES COMPILED, only the three standard axioms"
