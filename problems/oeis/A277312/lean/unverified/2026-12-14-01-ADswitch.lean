import ADtail
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

lemma joint_ratio {X k : ℕ} (hk : 0 < k) (hkX : k ≤ X) : ratio (joint k) ≤ W X := by
  have hx := hk.trans_le hkX
  apply ratio_bound hx (Nat.mul_pos hk (lam_pos hk))
  exact (Nat.mul_le_mul hkX ((lam_le_self hk).trans hkX)).trans
    (by rw [←sq]; exact Nat.pow_le_pow_right hx (by decide))

lemma fiber_log {X r : ℕ} (hr : r.Prime) :
    (∑ k ∈ cyclicInputs X, localWeight k *
      (if r ∈ (joint k).primeFactors then logShare r else 0)) ≤
    W X * mass (costFiber X r) * logShare r := by
  simp only [mul_ite,mul_zero,←sum_filter]
  rw [mass,mul_sum,sum_mul]
  apply sum_le_sum
  intro k hk
  obtain ⟨⟨hk0,hkX⟩,_⟩ := cyclic_mem.mp (mem_filter.mp hk).1
  rw [←mul_div_assoc,mul_one]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (joint_ratio hk0 hkX) (Nat.cast_nonneg _)) (logShare_nn _)

lemma tailCost_total {X R : ℕ} {A : ℝ} (hr : 1 ≤ R) (hx : 1 ≤ X) (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    (∑ k ∈ cyclicInputs X, localWeight k * tailCost X R k) ≤
      W X * (mass (Icc 1 X) * (1+2*A)) * (4/(R:ℝ)^4) * mass (Nat.primesLE X) := by
  have hw := W_pos hx
  have hm := mass_nonneg (Icc 1 X)
  simp only [tailCost,mul_sum]
  rw [sum_comm]
  have hs := mass_mono (show abovePrimes X (R^8) ⊆ Nat.primesLE X from filter_subset _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [show mass (abovePrimes X (R^8)) = ∑ r ∈ abovePrimes X (R^8), 1/(r:ℝ) from rfl,mul_sum]
  apply sum_le_sum
  intro r hrr
  obtain ⟨_,hp,hl⟩ := abovePrimes_spec.mp hrr
  refine (fiber_log hp).trans ?_
  have hf := costFiber_uniform ha h hp
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hf hw.le)
    (share_tiny hp hr hl) (logShare_nn r) (by positivity)).trans_eq ?_
  ring
#print axioms tailCost_total

end OMA.A277312
