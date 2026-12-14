import J35
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

variable {ι : Type*} [Fintype ι] {M : ι → Move P}

def mix (A : Finset (ZMod P)) (M : ι → Move P) (d : ℕ) (z : ZMod P) :=
  mu A z ^ 2 * lazyStep A z ^ tours d * boost M (repeats d) z

theorem mix_zero (ha : A.Nonempty) (M : ι → Move P) (d : ℕ) : mix A M d 0 = 1 := by
  have h (i) : (M i).factor 0 = 1 := by norm_num [Move.factor]
  have h' : lazyStep A 0 = 1 := by rw [lazyStep,mu_zero ha];norm_num
  simp [mix,h',mu_zero ha,boost,h]

theorem mix_high (hs : Separate A M) (hl : Fintype.card ι ≤ 32*d) :
    ∑ z ∈ univ.filter (High A), ‖mix A M d z‖ ≤ 3/2 := by
  apply le_trans _ ((hs.sum (repeats d)).trans (high_bound hl))
  apply sum_le_sum
  intro z hz
  rw [mix,norm_mul,norm_mul,norm_pow,norm_pow]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (mu_bound ..)) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (lazy_bound ..))

theorem mix_low (ha : A.Nonempty) (hd : P ≤ 2^d*A.card) (M : ι → Move P) :
    ∑ z ∈ univ.filter (fun z => ¬High A z), ‖mix A M d z‖ ≤ 1/4 := by
  let R := (31/32:ℝ)^tours d
  have hr : 0 ≤ R := by unfold R;positivity
  have ht (z) (hz : z ∈ univ.filter (fun z => ¬High A z)) :
      ‖mix A M d z‖ ≤ R*‖mu A z‖^2 := by
    rw [mix,norm_mul,norm_mul,norm_pow,norm_pow,mul_comm R]
    apply le_trans (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)) (boost_bound M (repeats d) z))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (lazy_gap (mem_filter.mp hz).2) _) (by positivity)
  apply (sum_le_sum ht).trans
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset ..) (fun _ _ _ => sq_nonneg _)) hr)
  apply le_trans _ (tour_bound d)
  apply mul_le_mul_of_nonneg_left _ hr
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha))
  rw [mass_mu ha]
  exact_mod_cast hd

end
end A239428.Cyclic
