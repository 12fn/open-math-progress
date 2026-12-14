import BandCount
namespace FourSquareRefinement.Sieve
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem smallPrime (h₄ : p%4=3) {s : ℕ} (hs : 0<s) (hp : 2^(300*s) ≤ p) :
    ∃ q : ℕ, Eligible p q ∧ q*2^s ≤ 2*p := by
  by_contra! hf
  have hu : 299*s*#(bad p) ≤ s*(144*p) := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left (299*s) (card_le_card (covered hf))
      _ ≤ _ := Nat.mul_le_mul_left (299*s) card_biUnion_le
      _ ≤ ∑ _i ∈ range s, 144*p := by
        rw [Finset.mul_sum]
        exact sum_le_sum fun _ hi => bandCount (mem_range.mp hi) hp
      _ = s*(144*p) := by simp
  have hl := Nat.mul_le_mul_left (299*s) (manyBad h₄)
  have hpos := mul_pos hs (Fact.out : p.Prime).pos
  linarith

def edge (p a b : ℕ) :=
  0 < a^2+b^2 ∧ IsSquare ((↑(a^2+b^2 : ℕ)) : ZMod p) ∧
    ¬IsSquare ((↑(a^2+4*b^2 : ℕ)) : ZMod p)

lemma edgeEven {a b : ℕ} (h : ¬ IsSquare ((↑(a^2+(2*b)^2 : ℕ)) : ZMod p))
    (ih : ∀ x y : ℕ, x^2+y^2 < a^2+(2*b)^2 → IsSquare ((↑(x^2+y^2 : ℕ)) : ZMod p)) :
    edge p a b := by
  obtain ⟨ha,hb⟩ := noAxis h
  have hb' : 0<b := by omega
  refine ⟨by positivity,ih _ _ (by nlinarith),?_⟩
  rwa [show a^2+4*b^2=a^2+(2*b)^2 by ring]

end FourSquareRefinement.Sieve
#print axioms FourSquareRefinement.Sieve.smallPrime
