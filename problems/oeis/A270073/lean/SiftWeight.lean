import SiftTail
namespace FourSquareRefinement.Sieve
open Finset

lemma weightedBound {p s : ℕ} (hp : 2^(21*(s+14)) ≤ p) (j : ℕ) (hj : j ≤ s) :
    (20*s+294)*(2*(∑ i ∈ range j, #(bucket p i)*(5*2^i+34))+
      #(siftTail p s j)*(5*2^j+68)) ≤ (20*j+292)*p := by
  induction j with
  | zero =>
    have ht := tailEstimate (i:=0) hp
    simp only [sum_range_zero,pow_zero] at ht ⊢
    linarith
  | succ j ih =>
    have h := bandDiff (p:=p) (i:=j) (s:=s) hj
    have h₁ := ih (by omega)
    have h₂ := tailEstimate (i:=j) hp
    rw [← h] at h₁ h₂
    rw [sum_range_succ,pow_succ]
    linarith only [h₁,h₂]

variable {p : ℕ} [Fact p.Prime]

lemma tightPrime (h₄ : p%4=3) {s : ℕ} (hp : 2^(21*(s+14)) ≤ p) :
    ∃ q : ℕ, Eligible p q ∧ q*2^s ≤ 2*p := by
  by_contra! hf
  have hu : #(bad p) ≤ ∑ i ∈ range s, #(bucket p i)*(5*2^i+34) := by
    refine (card_le_card (tightCover hf)).trans (card_biUnion_le.trans ?_)
    apply sum_le_sum
    intro i _
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=bucket p i) (fun q _ => halfChart_bound p q (2^i))
  have hl := Nat.mul_le_mul_left (20*s+294) ((manyBad h₄).trans (Nat.mul_le_mul_left 2 hu))
  have he := weightedBound hp s le_rfl
  have ht := Nat.mul_le_mul_left (20*s+294) (Nat.le_add_right
    (2*(∑ i ∈ range s, #(bucket p i)*(5*2^i+34))) (#(siftTail p s s)*(5*2^s+68)))
  linarith only [hl,ht,he,(Fact.out : p.Prime).pos]

end FourSquareRefinement.Sieve
#print axioms FourSquareRefinement.Sieve.tightPrime
