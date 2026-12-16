import Glayer
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma ap_mass_exists :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop, ProgressionBound (sizeR R) 1
      (A * R) (fun q => 1 / (q:ℝ)) := by
  have hb : (0:ℝ) < bandBase := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) base_ge)
  exact ⟨100*bandBase,by positivity,ap_initial⟩

lemma tilt_moment : ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℕ in atTop,
    ∑ k ∈ divPool R, factorWeight (tiltR R) k ≤ Real.exp (D * R) := by
  obtain ⟨A,hA,h⟩ := ap_mass_exists
  refine ⟨2*A*Real.exp (8*243),by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,log_size_upper,eventually_ge_atTop 2,hlog.eventually (eventually_ge_atTop 1)]
    with R ha hu hr hx
  obtain ⟨ht,ht'⟩ := tilt_range (R:=R) hx
  refine all_layers ht ht' (by positivity) ?_
  intro m hm
  obtain ⟨Y,hy,k,ho,hd⟩ := mem_divPool.mp hm
  have hp := lam_pos (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero ho.hs.ne_zero))
  have he := ap_product ht ht' hp ha (by positivity) (Nat.coprime_one_right _)
  have hh := he 1 (by decide) (Nat.coprime_one_left _)
  simp only [apPrimes,one_dvd,filter_true,Nat.totient_one,Nat.cast_one,div_one] at hh
  have hb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (ho.tilt_bound hr hx hu hy hd) (by norm_num : (0:ℝ) ≤ 8))
  unfold extendCost
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hb
    (by positivity))) (mul_nonneg (by norm_num) (factorWeight_nn _ _))).trans_eq ?_
  ring

lemma factorWeight_eq {m : ℕ} (hm : 0 < m) (t : ℝ) :
    factorWeight t m = Real.exp (t * (Real.log m - Real.log (carmichael m))) / m := by
  rw [factorWeight,tilt,tilt,mul_sub,Real.exp_sub]

lemma light_factor {C : ℝ} (hc : 0 < C) : ∀ᶠ R : ℕ in atTop,
    C * (R:ℝ)^2 * Real.log (sizeR R) ≤ Real.exp (10 * R) := by
  filter_upwards [log_error (c:=1) (by norm_num) (Real.log C), log_size_upper,
    eventually_ge_atTop 1] with R he hu hr
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C * (R:ℝ)^2)).trans ?_
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  nlinarith [Real.log_nonneg hr',Real.log_two_lt_d9]
#print axioms tilt_moment

end OMA.A277312
