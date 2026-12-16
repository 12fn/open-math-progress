import ABfast
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def shareLoss (r p : ℕ) :=
  logShare p / ((r:ℝ)+1)^2 + if p ∈ omitted Fast r then logShare p else 0

lemma shareLoss_nn (r p : ℕ) : 0 ≤ shareLoss r p := by
  have := logShare_nn p
  unfold shareLoss
  split <;> positivity

noncomputable def lossBound (r : ℕ) :=
  ∑ p ∈ Nat.primesLE (sizeR r), shareLoss r p

lemma lossBound_nn (r : ℕ) : 0 ≤ lossBound r :=
  sum_nonneg (fun _ _ => shareLoss_nn _ _)

lemma lossBound_est :
    ∀ᶠ r : ℕ in atTop, lossBound r ≤ 43 * blockUnit r := by
  classical
  filter_upwards [fast_regular.mass_bound,eventually_ge_atTop 1,
    size_tendsto.eventually (eventually_ge_atTop 2),
    log_size_top.eventually (eventually_ge_atTop 1)] with r hm hr hx hl
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h1 := share_cap hx hl
  have h2 : ∑ p ∈ omitted Fast r, logShare p ≤
      2*Real.log (sizeR r) * mass (omitted Fast r) := by
    rw [mass,mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact logShare_to_mass hp hu
  have h3 : 4*(1/(r:ℝ)^2) ≤ 16/((r:ℝ)+1)^2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : ((Nat.primesLE (sizeR r)).filter fun p => p ∈ omitted Fast r) = omitted Fast r :=
    subset_antisymm (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,hp⟩)
  unfold lossBound shareLoss blockUnit
  rw [sum_add_distrib,← sum_div,← sum_filter,h4]
  have h5 := h2.trans (mul_le_mul_of_nonneg_left (hm.trans h3)
    (mul_nonneg (by norm_num) (log_nat_nonneg _)))
  rw [← mul_div_assoc] at h5
  rw [← mul_div_assoc]
  exact (add_le_add (div_le_div_of_nonneg_right h1 (sq_nonneg _)) h5).trans
    (le_of_eq (by ring))
#print axioms lossBound_est

end OMA.A277312
