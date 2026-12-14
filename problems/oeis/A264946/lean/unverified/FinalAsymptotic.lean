namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section
lemma CoeffLimit.of_C_mul {p : PowerSeries ℝ} {a c : ℝ} (hc : c≠0) (hp : CoeffLimit (C c*p) a) : CoeffLimit p (a/c) := by
  have h := hp.div_const c
  apply h.congr
  intro n
  simp only [coeff_C_mul]
  field_simp

lemma arraySeries_limit : CoeffLimit arraySeries (81*(Real.sqrt 3/(2*Real.pi))) := by
  have h := (dominantShift_limit.add rationalShift_bound.limit_zero).add betaShift_bound.limit_zero
  rw [←arraySeries_decomposition] at h
  simp only [add_zero] at h
  have hc : CoeffLimit (C 15*(X*(X*(X*arraySeries)))) (1215/512*(Real.sqrt 3/(2*Real.pi))) := by
    convert h using 1 <;> ring
  have hh := (hc.of_C_mul (by norm_num : (15:ℝ)≠0)).of_X_mul.of_X_mul.of_X_mul
  convert hh using 1 <;> ring

lemma counting_limit : Tendsto (fun n : ℕ => (n:ℝ)*OMA.S_oeis_a264946.a n/8^n) atTop
    (𝓝 ((3:ℝ)^(7/2:ℝ)/(32*Real.pi))) := by
  have hp : (3:ℝ)^(7/2:ℝ)=27*Real.sqrt 3 := by
    rw [show (7/2:ℝ)=3+(1/2) by norm_num,Real.rpow_add (by norm_num),←Real.sqrt_eq_rpow]
    norm_num
  have h := arraySeries_limit.div_const 48
  have he : 81*(Real.sqrt 3/(2*Real.pi))/48=(3:ℝ)^(7/2:ℝ)/(32*Real.pi) := by rw [hp]; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [arraySeries_coeff n hn]
  ring

lemma counting_asymptotic : Asymptotics.IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a264946.a n:ℝ))
      (fun n : ℕ => (3:ℝ)^(7/2:ℝ)*(2:ℝ)^(3*(n:ℝ)-5)/(Real.pi*n)) := by
  let K := (3:ℝ)^(7/2:ℝ)/(32*Real.pi)
  have hK : K≠0 := by dsimp [K]; positivity
  have h := counting_limit.div_const K
  change Tendsto _ atTop (𝓝 (K/K)) at h
  rw [div_self hK] at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pw : (2:ℝ)^(3*(n:ℝ)-5)=(8:ℝ)^n/32 := by
    rw [Real.rpow_sub (by norm_num),Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    norm_num
  change ((n:ℝ)*OMA.S_oeis_a264946.a n/8^n)/K=(OMA.S_oeis_a264946.a n:ℝ)/_
  dsimp only
  rw [pw]
  dsimp [K]
  have hp : (3:ℝ)^(7/2:ℝ)≠0 := by positivity
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hp,hn',Real.pi_ne_zero] <;> ring
end
end A264946Proof
