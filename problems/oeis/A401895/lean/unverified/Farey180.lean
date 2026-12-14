import FastRatio
namespace A401895.Prefix
open Lean Elab Command

private def ratioTerm (v : Interval) : CommandElabM (TSyntax `term) :=
  `(Interval.mk $(quote v.a.toNat) $(quote v.b.toNat) $(quote v.c.toNat) $(quote v.d.toNat))

private def fourTerm (q : ℤ) (p : Edge) : CommandElabM (TSyntax `term) := do
  let makeBracket (x : ℤ) := bracket x (q^2) 1500 ⟨0,1,1,1⟩
  `(Four.mk $(←ratioTerm (makeBracket (q*p.b+p.u))) $(←ratioTerm (makeBracket (q*p.b-p.u)))
    $(←ratioTerm (makeBracket (q*p.a+p.v))) $(←ratioTerm (makeBracket (q*p.a-p.v))))

private def emitFarey (k exponent : Nat) : CommandElabM Unit := do
  let ws ← (frontier (k-1)).toArray.mapM (fourTerm (10^k))
  let name := mkIdent (.mkSimple ("fareyRows" ++ toString k))
  let check := mkIdent (.mkSimple ("fareyCheck" ++ toString k))
  elabCommand (← `(private def $name : List Four := [$[$ws],*]))
  elabCommand (← `(theorem $check :
    testFourList (10^$(quote k)) (10^$(quote exponent)) (frontier $(quote (k-1))) $name = true := by decide +kernel))

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
run_cmd emitFarey 180 177

theorem denominator180 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (len : 180 ≤ s.length) (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : 10^177 ≤ b :=
  denominator_from_witnesses small h7 h8 prod (j := 179) len fareyCheck180 x a b sign
    orientation hb ha sg ratio
end A401895.Prefix
#print axioms A401895.Prefix.denominator180
