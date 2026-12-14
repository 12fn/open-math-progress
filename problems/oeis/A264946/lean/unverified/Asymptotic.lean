namespace A264946Proof
open Filter
open scoped Topology

noncomputable def hyperCoeff (n : ℕ) : ℝ := ((3*n).factorial : ℝ) / (n.factorial : ℝ)^3

lemma hyperCoeff_stirling (n : ℕ) (hn : 0 < n) :
    hyperCoeff n * n / 27^n =
      Real.sqrt 3 / 2 * (Stirling.stirlingSeq (3*n) / Stirling.stirlingSeq n ^ 3) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  have hs : Real.sqrt (2*(n:ℝ)) ≠ 0 := by positivity
  have hs3 : Real.sqrt (2*(3*(n:ℝ))) = Real.sqrt 3 * Real.sqrt (2*(n:ℝ)) := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 3)]
    congr 1
    ring
  have hp : ((3*(n:ℝ))/Real.exp 1)^(3*n) =
      27^n * ((n:ℝ)/Real.exp 1)^(3*n) := by
    rw [show 3*(n:ℝ)/Real.exp 1 = 3*((n:ℝ)/Real.exp 1) by ring, mul_pow]
    rw [pow_mul]
    norm_num
  have hs_sq : Real.sqrt (2*(n:ℝ))^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
  have hs3_sq : Real.sqrt (3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold hyperCoeff Stirling.stirlingSeq
  push_cast
  rw [hs3, hp]
  rw [pow_mul]
  field_simp
  simp only [← div_pow, ← pow_mul]
  rw [Real.sq_sqrt (by positivity)]
  congr 1 <;> ring

lemma hyperCoeff_limit :
    Tendsto (fun n : ℕ => hyperCoeff n * n / 27^n) atTop
      (𝓝 (Real.sqrt 3 / (2*Real.pi))) := by
  have ht : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 3*n) tendsto_id
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp ht).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 3) (pow_ne_zero _ hpi)
  have hh := h.const_mul (Real.sqrt 3 / 2)
  have he : Real.sqrt 3 / 2 * (Real.sqrt Real.pi / Real.sqrt Real.pi^3) =
      Real.sqrt 3 / (2*Real.pi) := by
    have hs := Real.sq_sqrt Real.pi_pos.le
    field_simp
    nlinarith
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hyperCoeff_stirling n hn).symm

lemma hyperCoeff_recurrence (n : ℕ) :
    ((n:ℝ)+1)^2 * hyperCoeff (n+1) = 3*(3*n+1)*(3*n+2)*hyperCoeff n := by
  unfold hyperCoeff
  rw [show 3*(n+1) = (3*n+2)+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma hyperCoeff_difference (n : ℕ) :
    ((n:ℝ)+1)*hyperCoeff (n+1) - 27*n*hyperCoeff n = 6*hyperCoeff n/(n+1) := by
  have h := hyperCoeff_recurrence n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  apply (eq_div_iff hn).mpr
  nlinarith

lemma hyperCoeff_scaled_limit_zero :
    Tendsto (fun n : ℕ => hyperCoeff n / 27^n) atTop (𝓝 0) := by
  have h := hyperCoeff_limit.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def lowerCoeff : ℕ → ℝ
  | 0 => 0
  | n+1 => 6*hyperCoeff n/(n+1)

lemma lowerCoeff_limit :
    Tendsto (fun n : ℕ => lowerCoeff n * n / 27^n) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := hyperCoeff_scaled_limit_zero.const_mul (2/9)
  simp only [mul_zero] at h
  apply h.congr
  intro n
  simp only [lowerCoeff, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

noncomputable def hyperSeries : PowerSeries ℝ := PowerSeries.mk hyperCoeff
noncomputable def hyperTheta : PowerSeries ℝ := PowerSeries.mk (fun n => (n:ℝ)*hyperCoeff n)

lemma hyperTheta_identity :
    (1 - PowerSeries.C 27 * PowerSeries.X) * hyperTheta = PowerSeries.mk lowerCoeff := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [hyperTheta, lowerCoeff]
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      hyperTheta, PowerSeries.coeff_mk, lowerCoeff, Nat.cast_succ]
    simpa only [mul_assoc] using hyperCoeff_difference n

end A264946Proof
