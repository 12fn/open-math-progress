import BlockEnd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma long_prefix {u v s : ℕ} (hu : 0 < u) (hl : u*2^(s+2)<2*v) :
    ∑ j ∈ range (s+2), G (v*2^(s+5-j)) (u*2^j) < 0 := by
  have hv : 0 < v := by omega
  have hu' : u ≤ u*2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have hv' : v ≤ v*2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have h0 : 5*u ≤ v*2^(s+4) := by
    rw [show u*2^(s+2)=4*(u*2^s) by ring] at hl
    rw [show v*2^(s+4)=16*(v*2^s) by ring];omega
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.sub_zero,zero_add,pow_zero,mul_one,pow_one]
  rw [show v*2^(s+5)=2*(v*2^(s+4)) by ring,mul_comm u 2,add_assoc,add_comm (G _ (2*u))]
  apply add_neg_of_nonpos_of_neg _ (even_start hu h0)
  apply sum_nonpos
  intro j hj
  have hj' := mem_range.mp hj
  have h1 : 4*v ≤ v*2^(s+5-(j+1+1)) := by
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ (show 2^2 ≤ _ from Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : u*2^(j+1+1) ≤ u*2^(s+2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show u*2^(j+1+1)=2*(u*2^(j+1)) by ring] at h2 ⊢
  exact even_neg (by omega) (by positivity) (.inr (by omega))
