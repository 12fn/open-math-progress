import Mathlib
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
