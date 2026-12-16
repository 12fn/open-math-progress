import ADcover
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma wideStrip_budget {X : ℕ} (hx : 0 < X) :
    ∑ k ∈ cyclicInputs X, mass (wideStrip X k) ≤ 1+2*Real.log X := by
  have h : (cyclicInputs X).biUnion (wideStrip X) ⊆ Icc 1 (X^2) := by
    intro x hx
    obtain ⟨k,hk,hs⟩ := mem_biUnion.mp hx
    obtain ⟨⟨_,hkX⟩,hc⟩ := cyclic_mem.mp hk
    rw [sq]
    exact Icc_subset_Icc le_rfl (Nat.mul_le_mul_right _ hkX) (wideStrip_core hc hs).1
  have he : mass ((cyclicInputs X).biUnion (wideStrip X)) =
      ∑ k ∈ cyclicInputs X, mass (wideStrip X k) :=
    sum_biUnion (wideStrip_disjoint X (fun _ => X))
  rw [←he]
  exact (mass_mono h).trans ((mass_sides (pow_pos hx 2)).2.trans_eq (by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]))

lemma fullSum_upper :
    ∀ᶠ R : ℕ in atTop, fullSum (sizeR R) ≤ 6*Real.log (sizeR R) := by
  filter_upwards [log_size_upper,sound_level,eventually_ge_atTop 100,
    size_tendsto.eventually (eventually_ge_atTop 1)] with R hx hl hr hX
  let X := sizeR R
  have hr' : (100:ℝ) ≤ R := by exact_mod_cast hr
  have h1 : 80*(R:ℝ) ≤ Real.log X := by
    refine le_trans ?_ ((pow_le_pow_right₀ (by linarith : (1:ℝ)≤R) (by decide : 2≤16)).trans hl)
    nlinarith
  have h2 : 0 < Real.log X := by linarith
  have h3 : fullSum X * (Real.log X / 2) ≤ (1+2*Real.log X)*Real.log X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (wideStrip_budget hX) h2.le)
    rw [fullSum,sum_mul,sum_mul]
    apply sum_le_sum
    intro k hk
    obtain ⟨⟨hk,hkX⟩,_⟩ := cyclic_mem.mp hk
    rw [wideStrip_mass X hk,localWeight,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine le_trans ?_ (smooth_approx hX)
    apply mul_le_mul_of_nonneg_left _ (ratio_pos _).le
    have h4 := localCost_le (by omega : 1 ≤ R) hk hkX hx
    unfold localCost at h4
    linarith only [h1,h4]
  apply le_of_mul_le_mul_right _ h2
  linarith only [h3,mul_le_mul_of_nonneg_right (by linarith : 1 ≤ Real.log X) h2.le]
#print axioms fullSum_upper

end OMA.A277312
