#!/bin/bash
# Compiles LorenzFull/*.lean one file at a time and prints the axioms of the main theorem.
# Needs Lean 4.33.1 and a Lake project with a built Mathlib: set FC to its folder.
# Takes about 15 minutes on one core. Compiled files go to a temporary folder, which is removed at the end.
# Optional memory limit through systemd, for example MEM=4G.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
H=$(cd "$(dirname "$0")" && pwd); P=${FC:-$HOME/lean/formal-conjectures}
command -v lake > /dev/null || { echo "LEAN SKIPPED: lake is not on the path."; exit 0; }
[ -e "$P/lean-toolchain" ] || { echo "LEAN SKIPPED: no Lean project found. Set FC to its folder."; exit 0; }
if grep -nE '\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b' "$H"/LorenzFull/*.lean; then
  echo "A Lean file uses a forbidden word."; exit 1
fi
B=$(mktemp -d); mkdir "$B/LorenzFull"; trap 'rm -rf "$B"' EXIT
CAP=()
[ -z "${MEM:-}" ] || CAP=(systemd-run --user --scope -q -p "MemoryMax=$MEM" -p MemorySwapMax=0)
cd "$P" || exit 1
LP=$(lake env printenv LEAN_PATH) || { echo "FAILED: lake env"; exit 1; }
for m in Core Split CertA CertB CertC CertD CertE CertF CertG CertH CertI CertJ Main; do
  s=$(date +%s)
  "${CAP[@]}" lake env env "LEAN_PATH=$LP:$B" lean -R "$H" -o "$B/LorenzFull/$m.olean" "$H/LorenzFull/$m.lean" > "$B/$m.log" 2>&1
  c=$?; cut -c1-1500 "$B/$m.log" | head -40
  echo "$m: exit $c, $(( $(date +%s)-s )) s"
  [ $c -eq 0 ] || { echo "FAILED at $m"; exit 1; }
done
grep -qxF "'LorenzMean.isGreatest_mean_x2z_full' depends on axioms: [propext, Classical.choice, Quot.sound]" "$B/Main.log" || { echo "FAILED: unexpected axioms"; exit 1; }
echo "ALL LEAN FILES COMPILED, only the three standard axioms"
