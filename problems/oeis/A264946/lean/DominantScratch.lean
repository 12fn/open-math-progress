import Mathlib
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

namespace A264946Proof
open Filter Finset
open scoped Topology

theorem positive_triangular_limit (w : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (c : ℝ)
    (hw : ∀ n m, 0 ≤ w n m)
    (hcol : ∀ m, Tendsto (fun n => w n m) atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ m ∈ range (n+1), w n m) atTop (𝓝 1))
    (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n => ∑ m ∈ range (n+1), w n m * f m) atTop (𝓝 c) := by
  have herr : Tendsto (fun n => ∑ m ∈ range (n+1), w n m * (f m-c)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hf (ε/4) (by positivity)
    have hprefix : Tendsto (fun n => ∑ m ∈ range M, w n m * |f m-c|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range M) (fun m _ => (hcol m).mul_const |f m-c|)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hprefix (ε/2) (by positivity)
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hrow.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))
    refine ⟨max M (max N L),fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnL : L ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have he : n+1 = M+(n+1-M) := by omega
    have hsmall : ∑ m ∈ range M, w n m * |f m-c| < ε/2 := by
      have hh := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg (fun m _ => mul_nonneg (hw n m) (abs_nonneg _)))] at hh
      exact hh
    have htail : ∑ k ∈ range (n+1-M), w n (M+k)*|f (M+k)-c| ≤
        ε/4 * ∑ k ∈ range (n+1-M), w n (M+k) := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hk' := hM (M+k) (by omega)
      rw [Real.dist_eq] at hk'
      nlinarith [hw n (M+k)]
    have hmass : ∑ k ∈ range (n+1-M), w n (M+k) < 2 := by
      have htotal := hL n hnL
      rw [he, sum_range_add] at htotal
      have hpos : 0 ≤ ∑ k ∈ range M, w n k := sum_nonneg (fun k _ => hw n k)
      linarith
    rw [Real.dist_eq, sub_zero]
    calc
      |∑ m ∈ range (n+1), w n m*(f m-c)|
          ≤ ∑ m ∈ range (n+1), |w n m*(f m-c)| := abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ range (n+1), w n m*|f m-c| := by
        apply sum_congr rfl
        intro m _
        rw [abs_mul, abs_of_nonneg (hw n m)]
      _ = (∑ m ∈ range M, w n m*|f m-c|) +
          ∑ k ∈ range (n+1-M), w n (M+k)*|f (M+k)-c| := by nth_rw 1 [he]; rw [sum_range_add]
      _ < ε := by nlinarith
  have h := herr.add (hrow.mul_const c)
  simp only [zero_add, one_mul] at h
  apply h.congr
  intro n
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  ring
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

private abbrev PS := PowerSeries ℝ
noncomputable def negLogSeries : PS := mk (fun n => (n:ℝ)⁻¹)

lemma negLogSeries_constant : constantCoeff negLogSeries = 0 := by
  simp [negLogSeries, ← coeff_zero_eq_constantCoeff_apply]

lemma negLogSeries_derivative : (1-X) * derivative ℝ negLogSeries = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero =>
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, map_one, sub_zero]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [coeff_derivative, negLogSeries]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, coeff_derivative, negLogSeries, coeff_mk,
      coeff_one, Nat.succ_ne_zero, if_false]
    have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
    have hn2 : (n:ℝ)+1+1 ≠ 0 := by positivity
    simp [hn1, hn2]

lemma negLog_subst_derivative (q : PS) (hq : constantCoeff q = 0) :
    (1-q) * derivative ℝ (negLogSeries.subst q) = derivative ℝ q := by
  have hq' : HasSubst q := HasSubst.of_constantCoeff_zero hq
  have hh := congrArg (substAlgHom hq') negLogSeries_derivative
  simp only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hh
  rw [derivative_subst hq', ← mul_assoc, hh, one_mul]

lemma linear_negLog_derivative (a : ℝ) :
    (1-C a*X) * derivative ℝ (negLogSeries.subst (C a*X)) = C a := by
  have h := negLog_subst_derivative (C a*X) (by simp)
  simpa using h

lemma series_ne_zero_of_constant_one {f : PS} (h : constantCoeff f = 1) : f ≠ 0 := by
  intro he
  rw [he, map_zero] at h
  norm_num at h

lemma negLog_alpha (q : PS) (hq0 : constantCoeff q = 0)
    (hq : q*(1-2*X)^3 = 27*X^2) :
    negLogSeries.subst q = negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X) := by
  have hd := negLog_subst_derivative q hq0
  have he := congrArg (derivative ℝ) hq
  have hd2 : derivative ℝ (2:PS) = 0 := (derivative ℝ).map_natCast 2
  have hd3 : derivative ℝ (3:PS) = 0 := (derivative ℝ).map_natCast 3
  have hd27 : derivative ℝ (27:PS) = 0 := (derivative ℝ).map_natCast 27
  simp [derivative_pow, Derivation.leibniz, hd2, hd27] at he
  have hf : (1-q)*(1-2*X)^3 = (1-8*X)*(1+X)^2 := by
    linear_combination -hq
  have hn1 : (1+X : PS) ≠ 0 := series_ne_zero_of_constant_one (by simp)
  have hnT : ((1-8*X)*(1+X)*(1-2*X) : PS) ≠ 0 :=
    series_ne_zero_of_constant_one (by simp)
  have hder : derivative ℝ (negLogSeries.subst q) * ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    apply mul_right_cancel₀ hn1
    linear_combination (1-2*X)^4*hd + (1-2*X)*he + 6*hq -
      derivative ℝ (negLogSeries.subst q)*(1-2*X)*hf
  have h8 := linear_negLog_derivative 8
  have hm := linear_negLog_derivative (-1)
  have h2 := linear_negLog_derivative 2
  have hc8 : C (8:ℝ) = (8:PS) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PS) := map_natCast _ 2
  rw [hc8] at h8
  rw [hc2] at h2
  norm_num at hm
  have hright : derivative ℝ (negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X)) *
      ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    simp [Derivation.leibniz, hd2, hd3]
    linear_combination (1+X)*(1-2*X)*h8 + 2*(1-8*X)*(1-2*X)*hm -
      3*(1-8*X)*(1+X)*h2
  apply derivative.ext (mul_right_cancel₀ hnT (hder.trans hright.symm))
  have hc : ∀ q : PS, constantCoeff q = 0 → constantCoeff (negLogSeries.subst q) = 0 := by
    intro q hq
    exact constantCoeff_subst_eq_zero hq negLogSeries negLogSeries_constant
  simp [hc q hq0, hc (8*X) (by simp), hc (-X) (by simp), hc (2*X) (by simp)]
end
end A264946Proof

namespace A264946Proof
open PowerSeries Finset Filter
open scoped Topology
noncomputable section

abbrev PSReal := PowerSeries ℝ

def geomTwo : PSReal := rescale 2 (invOneSubPow ℝ 1).val
def alphaNorm : PSReal := 27*X^2*geomTwo^3

lemma geomTwo_pow (m : ℕ) : geomTwo^m = rescale 2 (invOneSubPow ℝ m).val := by
  induction m with
  | zero => simp [invOneSubPow_zero]
  | succ m ih =>
    rw [pow_succ, ih]
    unfold geomTwo
    rw [← map_mul, ← Units.val_mul, ← invOneSubPow_add]

lemma geomTwo_inverse : geomTwo*(1-2*X) = 1 := by
  have h := congrArg (rescale (2:ℝ)) (invOneSubPow ℝ 1).val_inv
  have hc : C (2:ℝ) = (2:PSReal) := map_natCast _ 2
  rw [map_mul, map_one] at h
  simp only [invOneSubPow_inv_eq_one_sub_pow, map_pow, pow_one, map_sub, map_one, rescale_X, hc] at h
  exact h

lemma alphaNorm_constant : constantCoeff alphaNorm = 0 := by simp [alphaNorm]

lemma alphaNorm_relation : alphaNorm*(1-2*X)^3 = 27*X^2 := by
  calc
    _ = 27*X^2*(geomTwo*(1-2*X))^3 := by unfold alphaNorm; ring
    _ = _ := by rw [geomTwo_inverse]; ring

lemma alphaNorm_pow_shift (m n : ℕ) (hm : 0 < m) :
    coeff (n+2*m) (alphaNorm^m) =
      (27:ℝ)^m * 2^n * ((3*m-1+n).choose (3*m-1) : ℝ) := by
  have hh : 0 < 3*m := by omega
  unfold alphaNorm
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [geomTwo_pow, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ (3*m) hh]
  have hc : (27:PSReal)^m = C ((27:ℝ)^m) := by rw [map_pow]; congr 1
  rw [hc]
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_rescale, coeff_mk]
  ring

lemma alphaNorm_coeff_nonneg (n m : ℕ) : 0 ≤ coeff n (alphaNorm^m) := by
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, coeff_one]
    split_ifs <;> norm_num
  by_cases hn : 2*m ≤ n
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2*m := ⟨n-2*m, by omega⟩
    rw [alphaNorm_pow_shift m k (by omega)]
    positivity
  · have hp : alphaNorm^m = (27:PSReal)^m * (X^(2*m)*geomTwo^(3*m)) := by
      unfold alphaNorm
      simp only [mul_pow, ← pow_mul]
      ring
    rw [hp]
    have hc : (27:PSReal)^m = C ((27:ℝ)^m) := by rw [map_pow]; congr 1
    rw [hc, coeff_C_mul, coeff_X_pow_mul', if_neg hn, mul_zero]

lemma coeff_subst_range (f q : PSReal) (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (f.subst q) = ∑ m ∈ range (n+1), coeff m f * coeff n (q^m) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hq)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hn
  have hmn : n < m := by simpa using hn
  have he : coeff n (q^m) = 0 := coeff_of_lt_order _
    ((show (n:ℕ∞) < m by exact_mod_cast hmn).trans_le (le_order_pow_of_constantCoeff_eq_zero m hq))
  exact hm (by simp [he])

lemma coeff_linear_negLog (a : ℝ) (n : ℕ) :
    coeff n (negLogSeries.subst (C a*X)) = a^n/(n:ℝ) := by
  have h := rescale_eq_subst a negLogSeries
  rw [smul_eq_C_mul] at h
  rw [← h, coeff_rescale]
  simp [negLogSeries, div_eq_mul_inv]

lemma coeff_negLog_alphaNorm (n : ℕ) :
    coeff n (negLogSeries.subst alphaNorm) =
      ((8:ℝ)^n+2*(-1)^n-3*2^n)/(n:ℝ) := by
  rw [negLog_alpha alphaNorm alphaNorm_constant alphaNorm_relation]
  have hc8 : C (8:ℝ) = (8:PSReal) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PSReal) := map_natCast _ 2
  have hcm : C (-1:ℝ)*X = (-X:PSReal) := by simp
  have hc3 : C (3:ℝ) = (3:PSReal) := map_natCast _ 3
  rw [← hc8, ← hc2, ← hc3, ← hcm]
  simp only [map_sub, map_add, coeff_C_mul, coeff_linear_negLog]
  ring
end
end A264946Proof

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

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def normalizedHyperSeries : PowerSeries ℝ := mk (fun m => hyperCoeff m / 27^m)
def normalizedLowerSeries : PowerSeries ℝ := mk (fun m => lowerCoeff m / 27^m)

lemma dominant_hyper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (normalizedHyperSeries.subst alphaNorm)/8^n)
      atTop (𝓝 (Real.sqrt 3/(2*Real.pi))) := by
  apply alpha_coefficient_transfer
  convert hyperCoeff_limit using 1
  ext m
  simp only [normalizedHyperSeries, coeff_mk]
  ring

lemma lower_hyper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (normalizedLowerSeries.subst alphaNorm)/8^n)
      atTop (𝓝 0) := by
  apply alpha_coefficient_transfer
  convert lowerCoeff_limit using 1
  ext m
  simp only [normalizedLowerSeries, coeff_mk]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter Finset
open scoped Topology
noncomputable section

lemma geometric_convolution_limit (b : ℕ → ℝ) (c r : ℝ)
    (hb : Tendsto b atTop (𝓝 c)) (hr : |r| < 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+1),
      r^k * ((n:ℝ)+1)/((n-k:ℕ)+1) * b (n-k)) atTop (𝓝 (c/(1-r))) := by
  obtain ⟨M,hMpos,hM⟩ := (Metric.isBounded_range_of_tendsto b hb).exists_pos_norm_le
  let F : ℕ → ℕ → ℝ := fun n k =>
    if k ≤ n then r^k * ((n:ℝ)+1)/((n-k:ℕ)+1) * b (n-k) else 0
  have hpoint : ∀ k, Tendsto (fun n => F n k) atTop (𝓝 (r^k*c)) := by
    intro k
    have ht : Tendsto (fun n : ℕ => ((n-k:ℕ):ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; linarith)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_sub_atTop_nat k))
    have hratio := (tendsto_const_nhds.div_atTop ht :
      Tendsto (fun n : ℕ => (k:ℝ)/(((n-k:ℕ):ℝ)+1)) atTop (𝓝 0))
    have h := ((hratio.const_add 1).const_mul (r^k)).mul (hb.comp (tendsto_sub_atTop_nat k))
    simp only [add_zero, mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    dsimp [F]
    rw [if_pos hn]
    have hnk : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub hn
    rw [hnk]
    have hpos : (n:ℝ)-(k:ℝ)+1 ≠ 0 := by
      have : (k:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp <;> ring
  have hsum : Summable (fun k : ℕ => M*((k:ℝ)+1)*|r|^k) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖|r|‖ < 1 by simpa using hr)
    have h2 := summable_geometric_of_abs_lt_one (show abs (abs r) < 1 by simpa using hr)
    apply ((h1.add h2).mul_left M).congr
    intro k
    ring
  have hbound : ∀ n k, ‖F n k‖ ≤ M*((k:ℝ)+1)*|r|^k := by
    intro n k
    by_cases hk : k ≤ n
    · have hd : (0:ℝ) < ((n-k:ℕ):ℝ)+1 := by positivity
      have hnke : (n:ℝ)+1 = ((n-k:ℕ):ℝ)+1+(k:ℝ) := by rw [Nat.cast_sub hk]; ring
      have hbnd := hM (b (n-k)) ⟨n-k,rfl⟩
      have hrat : ((n:ℝ)+1)/(((n-k:ℕ):ℝ)+1) ≤ (k:ℝ)+1 := by
        rw [div_le_iff₀ hd, hnke]
        nlinarith [Nat.cast_nonneg (α := ℝ) (n-k)]
      simp only [F, if_pos hk, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity), abs_of_pos hd]
      rw [Real.norm_eq_abs] at hbnd
      calc
        _ = |r|^k * (((n:ℝ)+1)/(((n-k:ℕ):ℝ)+1)) * |b (n-k)| := by ring
        _ ≤ |r|^k * ((k:ℝ)+1) * M := by gcongr
        _ = _ := by ring
    · simp only [F, if_neg hk, norm_zero]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence hsum hpoint (Eventually.of_forall hbound)
  have hs : (∑' k : ℕ, r^k*c) = c/(1-r) := by
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hr]
    ring
  rw [hs] at ht
  apply ht.congr
  intro n
  rw [tsum_eq_sum (s := range (n+1)) (fun k hk => by simp [F, show ¬ k ≤ n by simpa using hk])]
  apply sum_congr rfl
  intro k hk
  simp [F, show k ≤ n by simpa using hk]

lemma normalization_succ {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*f n/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n/8^n) atTop (𝓝 c) := by
  have hz := h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := h.add hz
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp <;> ring

lemma normalization_of_succ {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*f n/8^n) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := h.div_atTop ht
  have hh := h.sub hz
  simp only [sub_zero] at hh
  apply hh.congr
  intro n
  have hn' : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

lemma coeff_geometric_mul_limit (p : PowerSeries ℝ) (r c : ℝ) (hr : |r| < 8)
    (hp : Tendsto (fun n : ℕ => (n:ℝ)*coeff n p/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n ((mk (fun k => r^k))*p)/8^n)
      atTop (𝓝 (c/(1-r/8))) := by
  have hr' : |r/8| < 1 := by rw [abs_div]; norm_num; linarith
  have h := geometric_convolution_limit (fun n : ℕ => ((n:ℝ)+1)*coeff n p/8^n) c (r/8)
    (normalization_succ hp) hr'
  apply normalization_of_succ
  apply h.congr
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  rw [Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have hden : ((n-k:ℕ):ℝ)+1 ≠ 0 := by positivity
  have hpow : (8:ℝ)^n = 8^k*8^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [div_pow, hpow]
  field_simp <;> ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def CoeffLimit (p : PowerSeries ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)*coeff n p/8^n) atTop (𝓝 c)

lemma CoeffLimit.add {p q : PowerSeries ℝ} {a b : ℝ}
    (hp : CoeffLimit p a) (hq : CoeffLimit q b) : CoeffLimit (p+q) (a+b) := by
  unfold CoeffLimit at *
  convert Filter.Tendsto.add hp hq using 1
  ext n
  simp only [map_add]
  ring

lemma CoeffLimit.sub {p q : PowerSeries ℝ} {a b : ℝ}
    (hp : CoeffLimit p a) (hq : CoeffLimit q b) : CoeffLimit (p-q) (a-b) := by
  unfold CoeffLimit at *
  convert Filter.Tendsto.sub hp hq using 1
  ext n
  simp only [map_sub]
  ring

lemma CoeffLimit.C_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) (c : ℝ) :
    CoeffLimit (C c*p) (c*a) := by
  unfold CoeffLimit at *
  convert hp.const_mul c using 1
  ext n
  simp only [coeff_C_mul]
  ring

lemma CoeffLimit.X_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) :
    CoeffLimit (X*p) (a/8) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (normalization_succ hp).div_const 8
  apply h.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, pow_add, pow_one]
  ring

lemma CoeffLimit.of_X_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit (X*p) a) :
    CoeffLimit p (8*a) := by
  have h := ((tendsto_add_atTop_iff_nat 1).mpr hp).const_mul 8
  apply normalization_of_succ
  apply h.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, pow_add, pow_one]
  field_simp

lemma CoeffLimit.geom_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a)
    (r : ℝ) (hr : |r| < 8) : CoeffLimit (mk (fun k => r^k)*p) (a/(1-r/8)) :=
  coeff_geometric_mul_limit p r a hr hp

lemma CoeffLimit.invOneSubTwo_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) :
    CoeffLimit (geomTwo*p) (a/(1-2/8)) := by
  have he : geomTwo = mk (fun k => (2:ℝ)^k) := by
    ext k
    simp [geomTwo, coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose ℝ 0]
  rw [he]
  exact hp.geom_mul 2 (by norm_num)

lemma CoeffLimit.X_pow_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) (k : ℕ) :
    CoeffLimit (X^k*p) (a/8^k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    simpa only [pow_succ, mul_assoc, mul_left_comm, div_div] using ih.X_mul

lemma CoeffLimit.polynomial_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a)
    (P : Polynomial ℝ) :
    CoeffLimit (P.eval₂ C X * p) (P.eval (1/8) * a) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval₂_add, Polynomial.eval_add, add_mul] using hP.add hQ
  | monomial k c =>
    convert (hp.X_pow_mul k).C_mul c using 1
    · simp [Polynomial.eval₂_monomial, mul_assoc]
    · simp only [Polynomial.eval_monomial, one_div_pow]
      ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def dominantPolynomial : Polynomial ℝ :=
  6*Polynomial.X^2*(10*Polynomial.X^3-114*Polynomial.X^2+120*Polynomial.X+1)
def lowerPolynomial : Polynomial ℝ :=
  (46*Polynomial.X^4-374*Polynomial.X^3+330*Polynomial.X^2+22*Polynomial.X+1)*
    (1-2*Polynomial.X)
def dominantShift : PowerSeries ℝ :=
  dominantPolynomial.eval₂ C X *
    (geomTwo*(geomTwo*normalizedHyperSeries.subst alphaNorm)) -
  lowerPolynomial.eval₂ C X *
    (mk (fun k => (-1:ℝ)^k)*(mk (fun k => (-1:ℝ)^k)*normalizedLowerSeries.subst alphaNorm))

lemma dominantShift_limit :
    CoeffLimit dominantShift (1215/512*(Real.sqrt 3/(2*Real.pi))) := by
  have hf : CoeffLimit (normalizedHyperSeries.subst alphaNorm) (Real.sqrt 3/(2*Real.pi)) :=
    dominant_hyper_limit
  have hg : CoeffLimit (normalizedLowerSeries.subst alphaNorm) 0 := lower_hyper_limit
  have h1 := (hf.invOneSubTwo_mul.invOneSubTwo_mul).polynomial_mul dominantPolynomial
  have h2 := ((hg.geom_mul (-1) (by norm_num)).geom_mul (-1) (by norm_num)).polynomial_mul lowerPolynomial
  convert h1.sub h2 using 1
  · rfl
  · norm_num [dominantPolynomial, lowerPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow]
    ring

lemma CoeffLimit.constant (c : ℝ) : CoeffLimit (C c) 0 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [coeff_C, hn.ne']

lemma CoeffLimit.tail {p : PowerSeries ℝ} {c : ℝ} (hp : CoeffLimit p c) :
    CoeffLimit (mk (fun n => coeff (n+1) p)) (8*c) := by
  have hh := hp.sub (CoeffLimit.constant (coeff 0 p))
  simp only [sub_zero] at hh
  have he : p-C (coeff 0 p) = X*mk (fun n => coeff (n+1) p) := by
    ext n
    cases n <;> simp [coeff_succ_X_mul, coeff_C]
  rw [he] at hh
  exact hh.of_X_mul

lemma CoeffLimit.shift {p : PowerSeries ℝ} {c : ℝ} (hp : CoeffLimit p c) (k : ℕ) :
    CoeffLimit (mk (fun n => coeff (n+k) p)) (8^k*c) := by
  induction k with
  | zero => simpa only [CoeffLimit, Nat.add_zero, coeff_mk, pow_zero, one_mul] using hp
  | succ k ih =>
    convert ih.tail using 1
    · ext n; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · ring

def dominantSequence (n : ℕ) : ℝ := coeff (n+3) dominantShift

lemma dominantSequence_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*dominantSequence n/8^n) atTop
      (𝓝 (1215*(Real.sqrt 3/(2*Real.pi)))) := by
  have h := dominantShift_limit.shift 3
  simpa only [CoeffLimit, coeff_mk, dominantSequence,
    show (8:ℝ)^3*(1215/512*(Real.sqrt 3/(2*Real.pi)))=1215*(Real.sqrt 3/(2*Real.pi)) by ring] using h
end
end A264946Proof
