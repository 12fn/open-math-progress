namespace A264946Proof
open PowerSeries Filter Finset
open scoped Topology
noncomputable section

lemma alphaNorm_column_limit (m : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (alphaNorm^m)/(8:ℝ)^n) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · subst m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [coeff_one, hn.ne']
  have hm' : 0 < m := by omega
  apply (tendsto_add_atTop_iff_nat (2*m)).mp
  let C : ℝ := 27^m*2^(3*m-1)/8^(2*m)
  have ht : Tendsto (fun n : ℕ => C*((n:ℝ)+2*m)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).const_mul (2*(m:ℝ))
    have h := (h1.add h2).const_mul C
    convert h using 1 <;> try simp
    ext n
    ring
  apply squeeze_zero' (Eventually.of_forall (fun n => by
    have := alphaNorm_coeff_nonneg (n+2*m) m
    positivity)) _ ht
  filter_upwards [] with n
  rw [alphaNorm_pow_shift m n hm']
  have hchoose : (((3*m-1+n).choose (3*m-1) : ℕ):ℝ) ≤ (2:ℝ)^(3*m-1+n) := by
    exact_mod_cast Nat.choose_le_two_pow (3*m-1+n) (3*m-1)
  calc
    _ ≤ ((n:ℝ)+2*m)*(27^m*2^n*2^(3*m-1+n))/(8:ℝ)^(n+2*m) := by
      push_cast
      gcongr
    _ = C*((n:ℝ)+2*m)*(1/2:ℝ)^n := by
      have hp : (2:ℝ)^n*2^n/8^n = (1/2:ℝ)^n := by rw [← mul_pow, ← div_pow]; norm_num
      rw [pow_add, pow_add]
      calc
        _ = C*((n:ℝ)+2*m)*((2:ℝ)^n*2^n/8^n) := by dsimp [C]; ring
        _ = _ := by rw [hp]

def alphaWeight (n m : ℕ) : ℝ := (n:ℝ)*coeff n (alphaNorm^m)/8^n/(m:ℝ)

lemma alphaWeight_nonneg (n m : ℕ) : 0 ≤ alphaWeight n m := by
  unfold alphaWeight
  have h := alphaNorm_coeff_nonneg n m
  positivity

lemma alphaWeight_column (m : ℕ) : Tendsto (fun n => alphaWeight n m) atTop (𝓝 0) := by
  simpa [alphaWeight] using (alphaNorm_column_limit m).div_const (m:ℝ)

lemma alphaWeight_row (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ range (n+1), alphaWeight n m) =
      1 + 2*(-(1/8:ℝ))^n-3*(1/4:ℝ)^n := by
  have h := coeff_subst_range negLogSeries alphaNorm alphaNorm_constant n
  simp only [negLogSeries, coeff_mk] at h
  have hh := coeff_negLog_alphaNorm n
  unfold negLogSeries at hh
  rw [h] at hh
  have hn' : (n:ℝ) ≠ 0 := by positivity
  calc
    _ = (n:ℝ)/8^n * (∑ m ∈ range (n+1), (m:ℝ)⁻¹*coeff n (alphaNorm^m)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      simp [alphaWeight, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hh]
      rw [show (-(1/8:ℝ)) = (-1:ℝ)/8 by ring, div_pow,
        show (1/4:ℝ) = 2/8 by norm_num, div_pow]
      field_simp

lemma alphaWeight_row_limit :
    Tendsto (fun n => ∑ m ∈ range (n+1), alphaWeight n m) atTop (𝓝 1) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |-(1/8:ℝ)|<1)).const_mul 2
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ)<1)).const_mul 3
  have h := (h1.const_add 1).sub h2
  simp only [mul_zero, add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (alphaWeight_row n hn).symm

lemma alpha_coefficient_transfer (p : PSReal) (c : ℝ)
    (hp : Tendsto (fun m => coeff m p*(m:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (p.subst alphaNorm)/8^n) atTop (𝓝 c) := by
  have h := positive_triangular_limit alphaWeight (fun m => coeff m p*(m:ℝ)) c
    alphaWeight_nonneg alphaWeight_column alphaWeight_row_limit hp
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [coeff_subst_range p alphaNorm alphaNorm_constant, Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro m _
  by_cases hm : m = 0
  · subst m
    simp [alphaWeight, coeff_one, hn.ne']
  · unfold alphaWeight
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
end
end A264946Proof
