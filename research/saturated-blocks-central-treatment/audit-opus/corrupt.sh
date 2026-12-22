#!/bin/bash
# Usage: corrupt.sh <scratch lean dir with built .olean files>; edits copies there only.
cd "$1"
try(){ local name=$1 file=$2 old=$3 new=$4; mkdir -p c; rm -f c/*; cp *.olean c/
 python3 - "$file" "$old" "$new" <<'P'
import sys; f,o,n=sys.argv[1:]; s=open(f+'.lean').read(); assert s.count(o)>=1,(f,o); open('c/'+f+'.lean','w').write(s.replace(o,n))
P
 local ok=1 out; for m in Fold General Model Maximum; do [ -f c/$m.lean ] || cp $m.lean c/
  if [ -z "$started" ] && [ $m != $file ]; then continue; fi; started=1
  out=$(cd c; ../../scope ../run -DwarningAsError=true -o $m.olean $m.lean 2>&1) || { echo "$name: REJECTED at $m: $(echo "$out"|grep -m1 error)"; ok=0; break; }; done; started=; [ $ok = 1 ] && echo "$name: ACCEPTED"; }
try "control (no change)" Fold "def BlockPSD" "def BlockPSD"
try "drop PSD" Fold "  ∀ z : Fin k → ℝ, 0 ≤ Q ρ z" "  ∀ z : Fin k → ℝ, z = 0 → 0 ≤ Q ρ z"
try "reverse monotonicity" Maximum "a ≤ b → b < k → ρ b ≤ ρ a" "a ≤ b → b < k → ρ a ≤ ρ b"
try "drop monotonicity" Maximum "a ≤ b → b < k → ρ b ≤ ρ a" "a ≤ b → b < k → ρ b ≤ ρ b"
try "any position allowed" Maximum "(hc : ∀ p, Middle (c p))" "(hc : ∀ p, c p = c p)"
try "reverse conclusion" Maximum "EValue S ρ ≤ EValue D ρ" "EValue D ρ ≤ EValue S ρ"
try "b >= 1" Maximum "2 ≤ b" "1 ≤ b"
try "competitors not connected" Maximum "Connected D →" "Connected S →"
