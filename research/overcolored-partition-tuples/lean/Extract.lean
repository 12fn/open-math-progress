import Calculus
noncomputable section
namespace OC
open PowerSeries

/-- First extract multiples of five, then test a pair of classes mod five. -/
def Pass (f c : S) : Prop :=
  ∃ g : S, f-D (D (D (D f))) = g^5 ∧ D (D (D g)) = c * D g

lemma Dcast (n : ℕ) : D (n:S) = 0 := by simp [D]
lemma Dzero : D 0 = 0 := by simp [D]

set_option maxHeartbeats 3000000
-- The simplifier applies the product and power rules. Ring reasoning in
-- characteristic 5 then uses the invariant to prove the exact identity.
local macro "differentiate" h:ident : tactic =>
  `(tactic| (
    have hin := Law.inv $h
    simp only [Dmul, Dpow, Dadd, Dsub, Done, Dnum 2, Dnum 4, Dcast, Dzero,
      Law.da $h, Law.du $h, P, Nat.reduceSub, mul_zero, zero_mul, zero_add,
      add_zero, sub_zero, pow_one, mul_one, one_mul]
    unfold P at hin
    grind only))

variable {a u : S}

lemma row1 (h : Law a u) : Pass (a^15*u^19) 1 := by
  refine ⟨a^11*u^7*(4+2*u^8), ?_, ?_⟩ <;> differentiate h

lemma row2 (h : Law a u) : Pass (a^5) 1 := by
  refine ⟨a, ?_, ?_⟩ <;> differentiate h

lemma row3 (h : Law a u) : Pass (a^23*u^2) 1 := by
  refine ⟨a^11*u^2*(4+2*u^8), ?_, ?_⟩ <;> differentiate h

lemma row4 (h : Law a u) : Pass (a^7*u^13) 1 := by
  refine ⟨a^11*u^17, ?_, ?_⟩ <;> differentiate h

lemma row5 (h : Law a u) : Pass (a^5*u^10) 1 := by
  refine ⟨a*u^2, ?_, ?_⟩ <;> differentiate h

lemma row6 (h : Law a u) : Pass (a^15*u^21) (-1) := by
  refine ⟨a^11*u^9*(2+4*u^8), ?_, ?_⟩ <;> differentiate h

lemma row7 (h : Law a u) : Pass (a^5*u^5) (-1) := by
  refine ⟨a*u, ?_, ?_⟩ <;> differentiate h

lemma row8 (h : Law a u) : Pass (a^23*u^4) (-1) := by
  refine ⟨a^11*u^4*(2+4*u^8), ?_, ?_⟩ <;> differentiate h

lemma row9 (h : Law a u) : Pass (a^14*u^23) (-1) := by
  refine ⟨a^6*u^11, ?_, ?_⟩ <;> differentiate h
end OC
