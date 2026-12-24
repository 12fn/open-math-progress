import Mathlib

/-!
# The risk of a pre-test estimator has one peak

J. H. Venter and S. J. Steel, Some contributions to selection and estimation in the normal linear model,
Ann. Inst. Statist. Math. 44 (1992), 281-297, define in (3.8) and (3.9)

  `h(λ, α; l, ν) = (1 / l) E (λ² - U² - W) I[(U + λ)² + W ≤ α l V]`,

where `U` is standard normal, `W` is chi-square with `l - 1` degrees of freedom, `ν V` is chi-square with
`ν` degrees of freedom, all independent, and `V = 1` for `ν = ∞`. They conjecture on page 287 that `h` is
unimodal in `λ ≥ 0`. The theorem `pretest_risk_unimodal` at the end of this file proves it.

To check the statement, read the definitions `chiSq` and `h` and this theorem.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Nat

namespace PretestRisk

/-- The chi-square law with `n` degrees of freedom; `n = 0` gives the unit mass at `0`. -/
noncomputable def chiSq (n : ℝ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0 else gammaMeasure (n / 2) (1 / 2)

/-! ### Gamma laws with rate `1/2` -/

/-- the density on the positive half line -/
noncomputable def gd (r x : ℝ) : ℝ := (1 / 2) ^ r / Real.Gamma r * x ^ (r - 1) * Real.exp (-(x / 2))

lemma gd_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) : 0 ≤ gd r x := by
  have := Real.Gamma_pos_of_pos hr
  unfold gd; positivity

lemma measurable_gd (r : ℝ) : Measurable (gd r) := by unfold gd; fun_prop

lemma lintegral_gamma (r : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂gammaMeasure r (1 / 2) = ∫⁻ x in Ioi 0, ENNReal.ofReal (gd r x) * f x := by
  have hm : Measurable (gammaPDF r (1 / 2)) := (measurable_gammaPDFReal r _).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hf,
    ← setLIntegral_congr (Ioi_ae_eq_Ici (a := (0:ℝ))).symm, ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (by exact hx), Pi.mul_apply, gammaPDF_of_nonneg hx]
    simp only [gd]; congr 4; ring
  · rw [indicator_of_notMem (by exact hx), Pi.mul_apply, gammaPDF_of_neg (not_le.1 hx), zero_mul]

instance prob_gamma (r : ℝ) [hr : Fact (0 < r)] : IsProbabilityMeasure (gammaMeasure r (1 / 2)) :=
  isProbabilityMeasure_gammaMeasure hr.out (by norm_num)

lemma lintegral_gamma_mul {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal x * f x ∂gammaMeasure r (1 / 2)
      = ENNReal.ofReal (2 * r) * ∫⁻ x, f x ∂gammaMeasure (r + 1) (1 / 2) := by
  rw [lintegral_gamma _ (by fun_prop), lintegral_gamma _ hf, ← lintegral_const_mul]
  swap
  · have := measurable_gd (r + 1); fun_prop
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have hG := Real.Gamma_pos_of_pos hr
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (gd_nonneg hr hx.le),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have e : x ^ r = x ^ (r - 1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  simp only [gd, Real.Gamma_add_one hr.ne', add_sub_cancel_right, e,
    Real.rpow_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  field_simp

/-- moments of the square of a standard normal variable -/
lemma lintegral_gauss_sq (k : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, ENNReal.ofReal (u ^ (2 * k)) * f (u ^ 2) ∂gaussianReal 0 1
      = ENNReal.ofReal ((2 * k - 1)‼ : ℕ) * ∫⁻ x, f x ∂gammaMeasure (k + 1 / 2) (1 / 2) := by
  have hr : (0:ℝ) < k + 1 / 2 := by positivity
  have hG := Real.Gamma_pos_of_pos hr
  have hC := Real.Gamma_nat_add_half k
  have hsq2 : (√(2 * Real.pi)) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2 : 0 < √(2:ℝ) := by positivity
  -- both half lines
  have half (s : Set ℝ) (hs : MeasurableSet s) (h0 : ∀ u ∈ s, u ≠ 0) (hinj : InjOn (fun u : ℝ => u ^ 2) s)
      (him : (fun u : ℝ => u ^ 2) '' s = Ioi 0) :
      ∫⁻ u in s, gaussianPDF 0 1 u * (ENNReal.ofReal (u ^ (2 * k)) * f (u ^ 2))
        = ENNReal.ofReal (((2 * k - 1)‼ : ℕ) / 2) * ∫⁻ x in Ioi 0, ENNReal.ofReal (gd (k + 1 / 2) x) * f x := by
    rw [← lintegral_const_mul _ (by have := measurable_gd (k + 1/2); fun_prop), ← him,
      lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun u => 2 * u) hs
        (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt) hinj]
    refine setLIntegral_congr_fun hs fun u hu => ?_
    have hu0 := h0 u hu
    have hu2 : 0 < u ^ 2 := by positivity
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e1 : (u ^ 2) ^ ((k:ℝ) + 1 / 2 - 1) = u ^ (2 * k) / |u| := by
      rw [show (k:ℝ) + 1 / 2 - 1 = k - 1 / 2 by ring, Real.rpow_sub hu2, Real.rpow_natCast, ← pow_mul,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    have e2 : (1 / 2 : ℝ) ^ ((k:ℝ) + 1 / 2) = 1 / (2 ^ k * √2) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
      simp; ring
    have hd : (0:ℝ) < ((2 * k - 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
    simp only [gd, gaussianPDFReal, e1, e2, hC, abs_mul, abs_two]
    have hua : |u| ≠ 0 := abs_ne_zero.2 hu0
    simp only [NNReal.coe_one, mul_one, sub_zero, hsq2, neg_div]
    field_simp
  have hpos := half (Ioi 0) measurableSet_Ioi (fun u hu => ne_of_gt hu)
    (fun a ha b hb h => (pow_left_inj₀ (le_of_lt ha) (le_of_lt hb) two_ne_zero).1 h) (by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact pow_pos (show (0:ℝ) < u from hu) 2
      · intro hx; exact ⟨√x, Real.sqrt_pos.2 hx, Real.sq_sqrt (le_of_lt hx)⟩)
  have hneg := half (Iio 0) measurableSet_Iio (fun u hu => ne_of_lt hu)
    (fun a ha b hb h => by
      have ha : a < 0 := ha
      have hb : b < 0 := hb
      simp only at h
      nlinarith [(sq_eq_sq_iff_abs_eq_abs a b).1 h, abs_of_neg ha, abs_of_neg hb]) (by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩
        have hu : u < 0 := hu
        exact sq_pos_of_neg hu
      · intro hx; exact ⟨-√x, neg_lt_zero.2 (Real.sqrt_pos.2 hx), by simpa using Real.sq_sqrt (le_of_lt hx)⟩)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi,
    setLIntegral_congr (Iio_ae_eq_Iic (a := (0:ℝ))).symm, lintegral_gamma _ hf]
  simp only [Pi.mul_apply]
  rw [hpos, hneg, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- the sum of independent variables with gamma laws has a gamma law -/
lemma gamma_conv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (gammaMeasure a (1 / 2)) ∗ (gammaMeasure b (1 / 2)) = gammaMeasure (a + b) (1 / 2) := by
  have hab : 0 < a + b := by positivity
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  have hGab := Real.Gamma_pos_of_pos hab
  have := isProbabilityMeasure_gammaMeasure ha (show (0:ℝ) < 1 / 2 by norm_num)
  have := isProbabilityMeasure_gammaMeasure hb (show (0:ℝ) < 1 / 2 by norm_num)
  have := isProbabilityMeasure_gammaMeasure hab (show (0:ℝ) < 1 / 2 by norm_num)
  set β : ℝ → ℝ≥0∞ := fun u => (Icc 0 1).indicator (fun u => ENNReal.ofReal
    (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) * u ^ (a - 1) * (1 - u) ^ (b - 1))) u with hβ
  -- the density is a constant multiple
  have key : (gammaMeasure a (1 / 2)) ∗ (gammaMeasure b (1 / 2))
      = (∫⁻ u, β u) • gammaMeasure (a + b) (1 / 2) := by
    have hma : Measurable (gammaPDF a (1 / 2)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
    have hmb : Measurable (gammaPDF b (1 / 2)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
    have hmab : Measurable (gammaPDF (a + b) (1 / 2)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [gammaMeasure, gammaMeasure, conv_withDensity_eq_lconvolution hma hmb, gammaMeasure,
      ← withDensity_smul _ hmab]
    refine withDensity_congr_ae ?_
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with x hx0
    rw [lconvolution_def, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · rw [gammaPDF_of_neg hx, mul_zero]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      rcases lt_or_ge y 0 with hy | hy
      · rw [gammaPDF_of_neg hy, zero_mul]
      · rw [gammaPDF_of_neg (show -y + x < 0 by linarith), mul_zero]
    · have him : (fun u : ℝ => x * u) '' univ = univ := by
        rw [image_univ, range_eq_univ]
        exact fun y => ⟨y / x, by field_simp⟩
      rw [← lintegral_mul_const' _ _ (by simp [gammaPDF]), ← setLIntegral_univ, ← him,
        lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => x) MeasurableSet.univ
          (fun y _ => by simpa using ((hasDerivAt_id' y).const_mul x))
          (fun u _ v _ h => mul_left_cancel₀ hx.ne' h), setLIntegral_univ]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Icc (0:ℝ) 1
      · have hu0 := hu.1
        have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
        have e : -(x * u) + x = x * (1 - u) := by ring
        simp only [hβ]
        rw [indicator_of_mem hu, e, gammaPDF_of_nonneg (by positivity), gammaPDF_of_nonneg (by positivity),
          gammaPDF_of_nonneg hx.le, abs_of_pos hx, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : x ^ (a + b - 1) = x * x ^ (a - 1) * x ^ (b - 1) := by
          rw [mul_comm x, ← Real.rpow_add_one hx.ne', ← Real.rpow_add hx]; congr 1; ring
        have e2 : Real.exp (-(1 / 2 * x)) = Real.exp (-(1 / 2 * (x * u))) * Real.exp (-(1 / 2 * (x * (1 - u)))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1, e2, Real.rpow_add (by norm_num), Real.mul_rpow hx.le hu0, Real.mul_rpow hx.le hu1]
        field_simp
      · simp only [hβ]
        rw [indicator_of_notMem hu, zero_mul]
        rcases lt_or_ge u 0 with h | h
        · rw [gammaPDF_of_neg (mul_neg_of_pos_of_neg hx h)]; simp
        · have : 1 < u := by by_contra h'; exact hu ⟨h, not_lt.1 h'⟩
          rw [gammaPDF_of_neg (show -(x * u) + x < 0 by nlinarith)]; simp
  have h1 := congrArg (fun m : Measure ℝ => m univ) key
  simp only [measure_univ, Measure.smul_apply, smul_eq_mul, mul_one] at h1
  rw [key, ← h1, one_smul]

lemma gamma_conv_chiSq {a n : ℝ} (ha : 0 < a) (hn : 0 ≤ n) :
    (gammaMeasure a (1 / 2)) ∗ (chiSq n) = gammaMeasure (a + n / 2) (1 / 2) := by
  have := isProbabilityMeasure_gammaMeasure ha (show (0:ℝ) < 1 / 2 by norm_num)
  rcases hn.eq_or_lt with rfl | hn
  · rw [chiSq, if_pos rfl, Measure.conv_dirac_zero, zero_div, add_zero]
  · rw [chiSq, if_neg hn.ne', gamma_conv ha (by positivity)]

lemma isProbabilityMeasure_chiSq {n : ℝ} (hn : 0 ≤ n) : IsProbabilityMeasure (chiSq n) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [chiSq, if_true]; infer_instance
  · rw [chiSq, if_neg hn.ne']; exact isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)

lemma gamma_nonneg (r : ℝ) : ∀ᵐ x ∂gammaMeasure r (1 / 2), 0 ≤ x := by
  rw [ae_iff, ← lintegral_indicator_one (by measurability), lintegral_gamma _ (by
    exact measurable_one.indicator (by measurability))]
  rw [← lintegral_zero (μ := volume.restrict (Ioi (0:ℝ)))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  simp [hx.le]

lemma chiSq_nonneg (n : ℝ) : ∀ᵐ x ∂chiSq n, 0 ≤ x := by
  unfold chiSq; split_ifs
  · simp
  · exact gamma_nonneg _

/-- the main moment formula -/
lemma lintegral_pow_chiSq (k : ℕ) {n : ℝ} (hn : 0 ≤ n) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ENNReal.ofReal (p.1 ^ (2 * k)) * f (p.1 ^ 2 + p.2) ∂((gaussianReal 0 1).prod (chiSq n))
      = ENNReal.ofReal ((2 * k - 1)‼ : ℕ) * ∫⁻ x, f x ∂gammaMeasure ((n + 1) / 2 + k) (1 / 2) := by
  have := isProbabilityMeasure_chiSq hn
  have hr : (0:ℝ) < k + 1 / 2 := by positivity
  have := isProbabilityMeasure_gammaMeasure hr (show (0:ℝ) < 1 / 2 by norm_num)
  rw [show (n + 1) / 2 + (k:ℝ) = (k + 1 / 2) + n / 2 by ring, ← gamma_conv_chiSq hr hn,
    Measure.conv, lintegral_map hf (by fun_prop), lintegral_prod_symm _ (by fun_prop),
    lintegral_prod_symm _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun w => ?_
  exact lintegral_gauss_sq k (f := fun s => f (s + w)) (by fun_prop)




/-! ### The numbers `c k` rise and then fall -/

/-- Section 3 of the proof. `A k` is the chance that a chi-square variable with `l + 2 k` degrees of
freedom is at most the threshold (`s = l / 2`), and `D k = A k - A (k + 1)`. -/
lemma sign_pattern {s : ℝ} (hs : 0 < s) {A D q c : ℕ → ℝ} (hD : ∀ k, 0 < D k)
    (hAD : ∀ k, A k - A (k + 1) = D k) (hDq : ∀ k, D (k + 1) = q k * D k)
    (h1 : ∀ k j : ℕ, (s + k + 1) * q (k + 1 + j) < (s + k + 2) * q (k + 1))
    (h2 : ∀ k : ℕ, k * ((s + k + 2) * q (k + 1)) < (k + 1) * ((s + k + 1) * q k))
    (hA : Tendsto (fun k : ℕ => (s + k) * A (k + 1)) atTop (𝓝 0))
    (hc : ∀ k : ℕ, c k = 4 * k * A k - 2 * (s + k) * A (k + 1)) :
    0 < c 1 - c 0 ∧ ∃ K, 0 < K ∧ (∀ k < K, 0 ≤ c (k + 1) - c k) ∧ ∀ k, K ≤ k → c (k + 1) - c k < 0 := by
  have hA1 : Tendsto (fun k : ℕ => A (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ => s⁻¹ * |(s + k) * A (k + 1)|) (fun k => ?_) ?_
    · rw [abs_mul, abs_of_pos (by positivity : 0 < s + k), Real.norm_eq_abs, ← mul_assoc]
      refine le_mul_of_one_le_left (abs_nonneg _) ?_
      rw [inv_mul_eq_div, one_le_div hs]; simp
    · simpa using (hA.abs).const_mul s⁻¹
  have hA0 : Tendsto A atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).1 hA1
  have hsum (k : ℕ) : HasSum (fun j => D (k + j)) (A k) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (hD _).le)]
    have e (n : ℕ) : ∑ j ∈ Finset.range n, D (k + j) = A k - A (n + k) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, ← hAD, show k + n = n + k by ring, show n + 1 + k = n + k + 1 by ring]
        ring
    simp_rw [e]
    simpa using tendsto_const_nhds.sub ((tendsto_add_atTop_iff_nat k).2 hA0)
  have hApos (k : ℕ) : 0 < A k := by
    have := (hsum k).summable.tsum_pos (fun j => (hD _).le) 0 (hD _)
    rwa [(hsum k).tsum_eq] at this
  have hΔ (k : ℕ) : c (k + 1) - c k = 2 * (A (k + 1) + (s + k + 1) * D (k + 1) - 2 * k * D k) := by
    rw [hc, hc, ← hAD, ← hAD]; push_cast; ring
  -- `L k` decreases
  have hL (k : ℕ) : (s + k + 1) * D (k + 1) * A (k + 2) < (s + k + 2) * D (k + 2) * A (k + 1) := by
    have hlt (j : ℕ) : (s + k + 1) * D (k + 1) * D (k + 2 + j) < (s + k + 2) * D (k + 2) * D (k + 1 + j) := by
      rw [show k + 2 + j = k + 1 + j + 1 by ring, show k + 2 = k + 1 + 1 by ring, hDq (k + 1 + j), hDq (k + 1)]
      have := mul_lt_mul_of_pos_right (h1 k j) (mul_pos (hD (k + 1)) (hD (k + 1 + j)))
      nlinarith
    exact hasSum_lt (fun j => (hlt j).le) (hlt 0) ((hsum (k + 2)).mul_left _) ((hsum (k + 1)).mul_left _)
  -- one change of sign
  have step (k : ℕ) (h : c (k + 1) - c k ≤ 0) : c (k + 1 + 1) - c (k + 1) < 0 := by
    rw [hΔ] at h ⊢
    have hm : 0 < s + k + 1 := by positivity
    have hm' : 0 < s + k + 2 := by positivity
    have e1 := hDq k
    have e2 := hDq (k + 1)
    have hD2 := hD (k + 1 + 1)
    have hL := hL k
    have a1 : A (k + 1) ≤ 2 * k * D k - (s + k + 1) * D (k + 1) := by linarith
    have a2 : (s + k + 1) * D (k + 1) * (A (k + 2) + (s + k + 2) * D (k + 2))
        < (s + k + 2) * D (k + 2) * (2 * k * D k) := by
      have := mul_le_mul_of_nonneg_left a1 (mul_pos hm' (hD (k + 2))).le
      nlinarith
    have a3 : (s + k + 2) * D (k + 2) * (2 * k * D k) ≤ (s + k + 1) * D (k + 1) * (2 * (k + 1) * D (k + 1)) := by
      have := mul_lt_mul_of_pos_right (h2 k) (mul_pos (hD (k + 1)) (hD k))
      rw [show k + 2 = k + 1 + 1 by ring, e2]
      calc _ = 2 * (k * ((s + k + 2) * q (k + 1)) * (D (k + 1) * D k)) := by ring
        _ ≤ 2 * ((k + 1) * ((s + k + 1) * q k) * (D (k + 1) * D k)) := by linarith
        _ = _ := by rw [e1]; ring
    have a4 := lt_of_mul_lt_mul_left (a2.trans_le a3) (mul_pos hm (hD (k + 1))).le
    push_cast
    rw [show k + 1 + 1 = k + 2 by ring]
    linarith
  have h0 : 0 < c 1 - c 0 := by
    have := hΔ 0
    rw [zero_add] at this
    rw [this]
    have := hApos 1; have := hD 1; push_cast; nlinarith [mul_pos (show 0 < s + 0 + 1 by linarith) (hD 1)]
  -- the differences are not always nonnegative
  have hex : ∃ k, c (k + 1) - c k < 0 := by
    by_contra! hcon
    have hmono : Monotone c := monotone_nat_of_le_succ fun k => by linarith [hcon k]
    have hc0 : Tendsto c atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have e : (fun k : ℕ => c (k + 1)) = fun k : ℕ => 4 * ((s + k) * A (k + 1)) + 4 * (1 - s) * A (k + 1)
          - 2 * ((s + (k + 1 : ℕ)) * A (k + 1 + 1)) := by
        ext k; rw [hc]; push_cast; ring
      rw [e]
      simpa using ((hA.const_mul 4).add (hA1.const_mul (4 * (1 - s)))).sub
        (((tendsto_add_atTop_iff_nat 1).2 hA).const_mul 2)
    obtain ⟨k, hk⟩ := exists_nat_gt s
    have h3 := hmono.ge_of_tendsto hc0 k
    rw [hc] at h3
    have := hAD k; have := hD k; have := hApos k
    have hk0 : 0 < s + k := by positivity
    nlinarith [mul_pos (sub_pos.2 hk) (hApos k), mul_pos hk0 (hD k)]
  refine ⟨h0, Nat.find hex, ?_, fun k hk => not_lt.1 (Nat.find_min hex hk), fun k hk => ?_⟩
  · rw [Nat.find_pos]; simpa using h0.le
  · induction k, hk using Nat.le_induction with
    | base => exact Nat.find_spec hex
    | succ k _ ih => exact step k ih.le

/-! ### Poisson averages -/

/-- the exponential generating function of `c` -/
noncomputable def egf (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, c k * (x ^ k / k !)

lemma summable_egf {c : ℕ → ℝ} {B : ℝ} (hB : ∀ k, |c k| ≤ B) (x : ℝ) :
    Summable fun k => c k * (x ^ k / k !) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |x|).mul_left B) fun k => ?_
  rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (hB k) (by positivity)

lemma hasDerivAt_egf {c : ℕ → ℝ} {B : ℝ} (hB : ∀ k, |c k| ≤ B) (x : ℝ) :
    HasDerivAt (egf c) (egf (fun k => c (k + 1)) x) x := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set R := |x| + 1
  have hR : 0 < R := by positivity
  have hfac (n : ℕ) (y : ℝ) : ((n + 1 : ℕ) : ℝ) * y ^ n / (n + 1)! = y ^ n / n ! := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
    (u := fun n : ℕ => B * ((n : ℝ) * R ^ (n - 1) / n !)) (t := Metric.ball 0 R)
    (g := fun n y => c n * (y ^ n / n !)) (g' := fun n y => c n * ((n : ℝ) * y ^ (n - 1) / n !))
    (y₀ := x) (y := x) ?_ Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => ((hasDerivAt_pow n y).div_const _).const_mul _) ?_ (by simp [R]) (summable_egf hB x) (by simp [R])
  · have key : HasDerivAt (egf c) _ x := key
    refine key.congr_deriv ?_
    unfold egf
    rw [Summable.tsum_eq_zero_add]
    · simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, zero_add, Nat.add_sub_cancel, hfac]
    · rw [← summable_nat_add_iff 1]
      simp only [Nat.add_sub_cancel, hfac]
      exact summable_egf (fun k => hB (k + 1)) x
  · rw [← summable_nat_add_iff 1]
    simp only [Nat.add_sub_cancel, hfac]
    exact (Real.summable_pow_div_factorial R).mul_left B
  · intro n y hy
    have hy : |y| ≤ R := by simpa using (mem_ball_zero_iff.1 hy).le
    rw [norm_mul, norm_div, norm_mul, norm_pow, Real.norm_natCast, Real.norm_natCast, Real.norm_eq_abs,
      Real.norm_eq_abs]
    gcongr
    exact hB n

/-- Section 4 of the proof: a Poisson average of numbers that rise and then fall rises and then falls -/
lemma poisson_unimodal {c : ℕ → ℝ} {B : ℝ} (hB : ∀ k, |c k| ≤ B) {K : ℕ} (hK : 0 < K) (h0 : 0 < c 1 - c 0)
    (hle : ∀ k < K, 0 ≤ c (k + 1) - c k) (hgt : ∀ k, K ≤ k → c (k + 1) - c k < 0) :
    ∃ x₀ > 0, StrictMonoOn (fun x => Real.exp (-x) * egf c x) (Icc 0 x₀) ∧
      StrictAntiOn (fun x => Real.exp (-x) * egf c x) (Ici x₀) := by
  set d : ℕ → ℝ := fun k => c (k + 1) - c k with hd
  have hBd (k : ℕ) : |d k| ≤ B + B := (abs_sub _ _).trans (add_le_add (hB _) (hB _))
  have hderiv (x : ℝ) : HasDerivAt (fun x => Real.exp (-x) * egf c x) (Real.exp (-x) * egf d x) x := by
    have h1 : egf d x = egf (fun k => c (k + 1)) x - egf c x := by
      rw [egf, egf, egf, ← (summable_egf (fun k => hB (k + 1)) x).tsum_sub (summable_egf hB x)]
      simp [hd, sub_mul]
    refine (((hasDerivAt_neg x).exp).mul (hasDerivAt_egf hB x)).congr_deriv ?_
    rw [h1]; ring
  have hcont : Continuous (egf d) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_egf hBd x).continuousAt
  have hd0 : egf d 0 = d 0 := by
    rw [egf, tsum_eq_single 0 (fun k hk => by simp [hk])]; simp
  -- after division by `x ^ (K - 1)` the derivative decreases strictly
  have cross {x y : ℝ} (hx : 0 < x) (hxy : x < y) : egf d y * x ^ (K - 1) < egf d x * y ^ (K - 1) := by
    have hy := hx.trans hxy
    have term_low (k : ℕ) (hk : k < K) : y ^ k * x ^ (K - 1) ≤ x ^ k * y ^ (K - 1) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt hk)
      rw [hj, pow_add, pow_add]
      have : x ^ j ≤ y ^ j := by gcongr
      calc y ^ k * (x ^ k * x ^ j) = (x ^ k * y ^ k) * x ^ j := by ring
        _ ≤ (x ^ k * y ^ k) * y ^ j := by gcongr
        _ = _ := by ring
    have term_high (k : ℕ) (hk : K ≤ k) : x ^ k * y ^ (K - 1) < y ^ k * x ^ (K - 1) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show K - 1 + 1 ≤ k by omega)
      rw [hj, add_assoc, pow_add _ _ (1 + j), pow_add _ _ (1 + j)]
      have : x ^ (1 + j) < y ^ (1 + j) := by gcongr
      calc x ^ (K - 1) * x ^ (1 + j) * y ^ (K - 1) = (x ^ (K - 1) * y ^ (K - 1)) * x ^ (1 + j) := by ring
        _ < (x ^ (K - 1) * y ^ (K - 1)) * y ^ (1 + j) := by gcongr
        _ = _ := by ring
    have hterm (k : ℕ) : d k * (y ^ k / k !) * x ^ (K - 1) ≤ d k * (x ^ k / k !) * y ^ (K - 1) := by
      have hf : (0:ℝ) < k ! := by positivity
      rcases lt_or_ge k K with hk | hk
      · have := mul_le_mul_of_nonneg_left (term_low k hk) (div_nonneg (hle k hk) hf.le)
        calc _ = d k / k ! * (y ^ k * x ^ (K - 1)) := by ring
          _ ≤ d k / k ! * (x ^ k * y ^ (K - 1)) := this
          _ = _ := by ring
      · have := mul_lt_mul_of_neg_left (term_high k hk) (div_neg_of_neg_of_pos (hgt k hk) hf)
        calc _ = d k / k ! * (y ^ k * x ^ (K - 1)) := by ring
          _ ≤ d k / k ! * (x ^ k * y ^ (K - 1)) := this.le
          _ = _ := by ring
    refine hasSum_lt hterm (i := K) ?_ ((summable_egf hBd y).hasSum.mul_right _)
      ((summable_egf hBd x).hasSum.mul_right _)
    have := mul_lt_mul_of_neg_left (term_high K le_rfl) (div_neg_of_neg_of_pos (hgt K le_rfl)
      (show (0:ℝ) < (Nat.factorial K : ℝ) by positivity))
    calc _ = d K / K ! * (y ^ K * x ^ (K - 1)) := by ring
      _ < d K / K ! * (x ^ K * y ^ (K - 1)) := this
      _ = _ := by ring
  -- the derivative is negative somewhere
  have hneg : ∃ x > 0, egf d x < 0 := by
    set M := ∑ k ∈ Finset.range K, d k / k ! with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun k hk => div_nonneg (hle k (Finset.mem_range.1 hk)) (by positivity)
    have hdK : 0 < -(d K / K !) := neg_pos.2 (div_neg_of_neg_of_pos (hgt K le_rfl) (by positivity))
    set x := 1 + M / -(d K / K !) with hxdef
    have hx1 : 1 ≤ x := by rw [hxdef]; have := div_nonneg hM0 hdK.le; linarith
    have hx0 : 0 < x := by linarith
    refine ⟨x, hx0, ?_⟩
    have hs := summable_egf hBd x
    have h1 : egf d x ≤ ∑ k ∈ Finset.range (K + 1), d k * (x ^ k / k !) := by
      have := hs.sum_add_tsum_nat_add (K + 1)
      rw [egf, ← this]
      have : ∑' k, d (k + (K + 1)) * (x ^ (k + (K + 1)) / (k + (K + 1))!) ≤ 0 :=
        tsum_nonpos fun k => mul_nonpos_of_nonpos_of_nonneg (hgt _ (by omega)).le (by positivity)
      linarith
    have h2 : ∑ k ∈ Finset.range K, d k * (x ^ k / k !) ≤ M * x ^ (K - 1) := by
      rw [hM, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      have : x ^ k ≤ x ^ (K - 1) := pow_le_pow_right₀ hx1 (by omega)
      calc _ = d k / k ! * x ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (div_nonneg (hle k hk) (by positivity))
    have h3 : d K * (x ^ K / K !) = d K / K ! * x * x ^ (K - 1) := by
      conv_lhs => rw [show K = K - 1 + 1 by omega, pow_succ]
      rw [show K - 1 + 1 = K by omega]; ring
    rw [Finset.sum_range_succ, h3] at h1
    have h4 : M + d K / K ! * x < 0 := by
      have : -(d K / K !) * x = -(d K / K !) + M := by
        rw [hxdef, mul_add, mul_one, mul_div_cancel₀ _ hdK.ne']
      linarith
    have := mul_neg_of_neg_of_pos h4 (pow_pos hx0 (K - 1))
    nlinarith
  obtain ⟨x₁, hx₁, hx₁n⟩ := hneg
  obtain ⟨x₀, ⟨hx₀, _⟩, hz⟩ := intermediate_value_Icc' hx₁.le hcont.continuousOn
    ⟨hx₁n.le, by rw [hd0]; exact h0.le⟩
  have hx₀ : 0 < x₀ := by
    refine lt_of_le_of_ne hx₀ fun h => ?_
    rw [← h, hd0] at hz
    exact h0.ne' hz
  refine ⟨x₀, hx₀, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    refine mul_pos (Real.exp_pos _) ?_
    have := cross hx.1 hx.2
    rw [hz, zero_mul] at this
    exact pos_of_mul_pos_left this (pow_pos hx₀ _).le
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    have := cross hx₀ hx
    rw [hz, zero_mul] at this
    exact neg_of_mul_neg_left this (pow_pos hx₀ _).le

/-! ### Distribution functions of gamma laws -/

/-- the distribution function of the gamma law with parameters `r` and `1/2` -/
noncomputable def F (r t : ℝ) : ℝ := (gammaMeasure r (1 / 2)).real (Iic t)

lemma F_nonneg (r t : ℝ) : 0 ≤ F r t := measureReal_nonneg

lemma F_le_one {r : ℝ} (hr : 0 < r) (t : ℝ) : F r t ≤ 1 := by
  have := isProbabilityMeasure_gammaMeasure hr (show (0:ℝ) < 1 / 2 by norm_num)
  exact measureReal_le_one

lemma measurable_F {r : ℝ} (hr : 0 < r) : Measurable (F r) := by
  have := isProbabilityMeasure_gammaMeasure hr (show (0:ℝ) < 1 / 2 by norm_num)
  exact Monotone.measurable fun a b h => measureReal_mono (Iic_subset_Iic.2 h)

lemma F_eq (r t : ℝ) : F r t = (∫⁻ x, (Iic t).indicator 1 x ∂gammaMeasure r (1 / 2)).toReal := by
  rw [lintegral_indicator_one measurableSet_Iic]; rfl

lemma F_succ_eq {r : ℝ} (hr : 0 < r) (t : ℝ) :
    2 * r * F (r + 1) t = (∫⁻ x, ENNReal.ofReal x * (Iic t).indicator 1 x ∂gammaMeasure r (1 / 2)).toReal := by
  rw [lintegral_gamma_mul hr (measurable_one.indicator measurableSet_Iic), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), F_eq]

lemma F_succ_le {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) : 2 * r * F (r + 1) t ≤ t * F r t := by
  have := isProbabilityMeasure_gammaMeasure hr (show (0:ℝ) < 1 / 2 by norm_num)
  rw [F_succ_eq hr, F_eq r t, ← ENNReal.toReal_ofReal_mul _ _ ht,
    ← lintegral_const_mul _ (measurable_one.indicator measurableSet_Iic)]
  refine ENNReal.toReal_mono ?_ (lintegral_mono fun x => ?_)
  · rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Iic), lintegral_indicator_one measurableSet_Iic]
    finiteness
  · by_cases hx : x ∈ Iic t
    · simp only [indicator_of_mem hx]
      gcongr
      exact hx
    · simp [indicator_of_notMem hx]

/-- the difference of two such functions -/
noncomputable def dd (r t : ℝ) : ℝ := (t / 2) ^ r * Real.exp (-(t / 2)) / Real.Gamma (r + 1)

lemma F_eq_integral {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) : F r t = ∫ x in 0..t, gd r x := by
  rw [F_eq, lintegral_gamma _ (measurable_one.indicator measurableSet_Iic),
    intervalIntegral.integral_of_le ht, integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => gd_nonneg hr hx.1.le)
      (measurable_gd r).aestronglyMeasurable, ← Ioi_inter_Iic, inter_comm,
    ← Measure.restrict_restrict measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
  congr 1
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Iic t <;> simp [hx]

lemma F_sub {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) : F r t - F (r + 1) t = dd r t := by
  have hG := Real.Gamma_pos_of_pos hr
  have hint {r : ℝ} (hr : 0 < r) : IntervalIntegrable (gd r) volume 0 t :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _).mul_continuousOn (by fun_prop)
  rw [F_eq_integral hr ht, F_eq_integral (by positivity) ht,
    ← intervalIntegral.integral_sub (hint hr) (hint (by positivity)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := dd r) ht ?_ ?_ ((hint hr).sub (hint (by positivity)))]
  · simp [dd, Real.zero_rpow hr.ne']
  · unfold dd
    have : ContinuousOn (fun t : ℝ => (t / 2) ^ r) (Icc 0 t) :=
      (by fun_prop : Continuous fun t : ℝ => t / 2).continuousOn.rpow_const fun _ _ => Or.inr hr.le
    fun_prop
  · intro x hx
    have hx : 0 < x := hx.1
    unfold dd
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t / 2))) (Real.exp (-(x / 2)) * -(1 / 2)) x := h1.neg.exp
    refine ((((h1.rpow_const (p := r) (Or.inl (by positivity))).mul h2).div_const _)).congr_deriv ?_
    have e : (x / 2) ^ r = (x / 2) ^ (r - 1) * (x / 2) := by
      rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
    have e1 : (x / 2) ^ (r - 1) = x ^ (r - 1) * (1 / 2) ^ (r - 1) := by
      rw [← Real.mul_rpow hx.le (by norm_num)]; congr 1; ring
    have e2 : (1 / 2 : ℝ) ^ r = (1 / 2) ^ (r - 1) * (1 / 2) := by
      rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
    have e3 : x ^ r = x ^ (r - 1) * x := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    simp only [gd, Real.Gamma_add_one hr.ne', add_sub_cancel_right, e, e1, e2, e3,
      Real.rpow_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
    field_simp
    ring

/-! ### The risk for a fixed threshold `t` -/

/-- the integrand in definition (3.8), where `t` stands for `α l V` and `p = (U, W)` -/
noncomputable def g (lam t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if (p.1 + lam) ^ 2 + p.2 ≤ t then lam ^ 2 - p.1 ^ 2 - p.2 else 0

/-- the numbers `c k` for a fixed threshold -/
noncomputable def ct (s : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  4 * k * F (s + k) t - 2 * (s + k) * F (s + k + 1) t

section fixed

variable {n : ℝ} (hn : 0 ≤ n)
include hn

lemma ae_snd_nonneg : ∀ᵐ p ∂((gaussianReal 0 1).prod (chiSq n)), 0 ≤ p.2 := by
  have := isProbabilityMeasure_chiSq hn
  exact Measure.quasiMeasurePreserving_snd.ae (chiSq_nonneg n)

lemma mom1 (k : ℕ) (t : ℝ) :
    ∫ p, (if p.1 ^ 2 + p.2 ≤ t then p.1 ^ (2 * k) else 0) ∂((gaussianReal 0 1).prod (chiSq n))
      = ((2 * k - 1)‼ : ℕ) * F ((n + 1) / 2 + k) t := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => by
      simp only [Pi.zero_apply, pow_mul]; split_ifs <;> positivity)
    (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)).aestronglyMeasurable,
    F_eq, ← ENNReal.toReal_ofReal_mul _ _ (by positivity),
    ← lintegral_pow_chiSq k hn (measurable_one.indicator measurableSet_Iic)]
  congr 1
  refine lintegral_congr fun p => ?_
  by_cases h : p.1 ^ 2 + p.2 ≤ t <;> simp [h, indicator]

lemma mom2 (k : ℕ) (t : ℝ) :
    ∫ p, (if p.1 ^ 2 + p.2 ≤ t then p.1 ^ (2 * k) * (p.1 ^ 2 + p.2) else 0) ∂((gaussianReal 0 1).prod (chiSq n))
      = ((2 * k - 1)‼ : ℕ) * (2 * ((n + 1) / 2 + k) * F ((n + 1) / 2 + k + 1) t) := by
  rw [integral_eq_lintegral_of_nonneg_ae (by
      filter_upwards [ae_snd_nonneg hn] with p hp
      simp only [Pi.zero_apply, pow_mul]; split_ifs <;> positivity)
    (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)).aestronglyMeasurable,
    F_succ_eq (by positivity), ← ENNReal.toReal_ofReal_mul _ _ (by positivity),
    ← lintegral_pow_chiSq k hn (f := fun x => ENNReal.ofReal x * (Iic t).indicator 1 x)
      (ENNReal.measurable_ofReal.mul (measurable_one.indicator measurableSet_Iic))]
  congr 1
  refine lintegral_congr fun p => ?_
  by_cases h : p.1 ^ 2 + p.2 ≤ t
  · simp only [h, if_true, indicator, mem_Iic, Pi.one_apply, mul_one]
    rw [ENNReal.ofReal_mul (by rw [pow_mul]; positivity)]
  · simp [h, indicator]

omit hn in
lemma hasSum_sinh' (x : ℝ) : HasSum (fun k : ℕ => x ^ (2 * k) / (2 * k)! * (4 * k)) (2 * x * Real.sinh x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  refine Eq.mp (congrArg (HasSum · _) (funext fun k => ?_)) ((Real.hasSum_sinh x).mul_left (2 * x))
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1), pow_succ x (2 * k + 1)]
  have : ((2 * k + 1)! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

omit hn in
/-- the shift of the normal law, by its density -/
lemma shift_inner (t lam w : ℝ) :
    ∫ u, g lam t (u, w) ∂gaussianReal 0 1 = Real.exp (-(lam ^ 2 / 2)) *
      ∫ u, (if u ^ 2 + w ≤ t then (2 * (lam * u) - (u ^ 2 + w)) * Real.exp (lam * u) else 0) ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_const_mul, ← integral_sub_right_eq_self _ lam]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [g, sub_add_cancel, smul_eq_mul]
  split_ifs
  · have e : gaussianPDFReal 0 1 (u - lam)
        = Real.exp (-(lam ^ 2 / 2)) * gaussianPDFReal 0 1 u * Real.exp (lam * u) := by
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      rw [mul_left_comm, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [e]; ring
  · simp

omit hn in
lemma bound_u {t u w : ℝ} (hw : 0 ≤ w) (h : u ^ 2 + w ≤ t) : |u| ≤ √t :=
  Real.abs_le_sqrt (by linarith)

omit hn in
/-- the symmetry `u ↦ -u` -/
lemma symm_inner {t w : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (lam : ℝ) :
    ∫ u, (if u ^ 2 + w ≤ t then (2 * (lam * u) - (u ^ 2 + w)) * Real.exp (lam * u) else 0) ∂gaussianReal 0 1
      = ∫ u, (if u ^ 2 + w ≤ t then 2 * (lam * u) * Real.sinh (lam * u)
        - (u ^ 2 + w) * Real.cosh (lam * u) else 0) ∂gaussianReal 0 1 := by
  set H : ℝ → ℝ := fun u => if u ^ 2 + w ≤ t then (2 * (lam * u) - (u ^ 2 + w)) * Real.exp (lam * u) else 0 with hH
  have hm : Measurable H :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hint : Integrable H (gaussianReal 0 1) := by
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((2 * (|lam| * √t) + t) * Real.exp (|lam| * √t)) (ae_of_all _ fun u => ?_)
    simp only [hH]
    split_ifs with h
    · have h1 : |lam * u| ≤ |lam| * √t := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound_u hw h) (abs_nonneg _)
      have h2 := abs_le.1 h1
      have h3 : 0 ≤ u ^ 2 + w := by positivity
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (Real.exp_le_exp.2 h2.2) (Real.exp_pos _).le (by positivity)
      · linarith [h2.1]
      · linarith [h2.2]
    · simp only [norm_zero]; positivity
  have hneg : ∫ u, H (-u) ∂gaussianReal 0 1 = ∫ u, H u ∂gaussianReal 0 1 := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_rhs => rw [← h]
    rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  have hint' : Integrable (fun u => H (-u)) (gaussianReal 0 1) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    have h3 : Integrable H ((gaussianReal 0 1).map fun x => -x) := by rwa [h]
    exact h3.comp_measurable (by fun_prop)
  have h2 : ∫ u, H u ∂gaussianReal 0 1 = (∫ u, (H u + H (-u)) ∂gaussianReal 0 1) / 2 := by
    rw [integral_add hint hint', hneg]; ring
  rw [h2, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [hH, neg_sq]
  split_ifs
  · rw [Real.sinh_eq, Real.cosh_eq, mul_neg]; ring
  · simp

lemma shift {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    ∫ p, g lam t p ∂((gaussianReal 0 1).prod (chiSq n)) = Real.exp (-(lam ^ 2 / 2)) *
      ∫ p, (if p.1 ^ 2 + p.2 ≤ t then 2 * (lam * p.1) * Real.sinh (lam * p.1)
        - (p.1 ^ 2 + p.2) * Real.cosh (lam * p.1) else 0) ∂((gaussianReal 0 1).prod (chiSq n)) := by
  have := isProbabilityMeasure_chiSq hn
  have hS := Real.sqrt_nonneg t
  rw [integral_prod_symm, integral_prod_symm, ← integral_const_mul]
  · refine integral_congr_ae ?_
    filter_upwards [chiSq_nonneg n] with w hw
    rw [shift_inner, symm_inner hw ht]
  · refine Integrable.of_bound (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const).aestronglyMeasurable
      (2 * (|lam| * √t) * Real.cosh (|lam| * √t) + t * Real.cosh (|lam| * √t)) ?_
    filter_upwards [ae_snd_nonneg hn] with p hp
    split_ifs with h
    · have h1 : |lam * p.1| ≤ |lam| * √t := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound_u hp h) (abs_nonneg _)
      have h2 : Real.cosh (lam * p.1) ≤ Real.cosh (|lam| * √t) :=
        Real.cosh_le_cosh.2 (h1.trans (le_abs_self _))
      have h3 : |Real.sinh (lam * p.1)| ≤ Real.cosh (|lam| * √t) := by
        rw [Real.abs_sinh]
        exact (Real.sinh_lt_cosh _).le.trans (by rwa [Real.cosh_abs])
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul 2, abs_two, abs_mul (p.1 ^ 2 + p.2),
        abs_of_nonneg (show 0 ≤ p.1 ^ 2 + p.2 by positivity), abs_of_pos (Real.cosh_pos _)]
      gcongr
    · simp only [norm_zero]; have := Real.cosh_pos (|lam| * √t); positivity
  · refine Integrable.of_bound (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const).aestronglyMeasurable (2 * (|lam| * √t) + t) ?_
    filter_upwards [ae_snd_nonneg hn] with p hp
    simp only [g]
    split_ifs with h
    · have h1 : |lam * (p.1 + lam)| ≤ |lam| * √t := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound_u hp h) (abs_nonneg _)
      have h2 := abs_le.1 h1
      have h3 : 0 ≤ (p.1 + lam) ^ 2 + p.2 := by positivity
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [norm_zero]; positivity

/-- Lemma 1 of the proof, for a fixed threshold -/
lemma risk_fixed {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    ∫ p, g lam t p ∂((gaussianReal 0 1).prod (chiSq n))
      = Real.exp (-(lam ^ 2 / 2)) * egf (fun k => ct ((n + 1) / 2) k t) (lam ^ 2 / 2) := by
  have := isProbabilityMeasure_chiSq hn
  rw [shift hn ht]
  congr 1
  have hmeas (G : ℝ × ℝ → ℝ) (hG : Measurable G) :
      Measurable fun p : ℝ × ℝ => if p.1 ^ 2 + p.2 ≤ t then G p else 0 :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) hG measurable_const
  have hu (p : ℝ × ℝ) (hp : 0 ≤ p.2) (h : p.1 ^ 2 + p.2 ≤ t) : |p.1| ≤ √t :=
    bound_u hp h
  have key := hasSum_integral_of_dominated_convergence (μ := (gaussianReal 0 1).prod (chiSq n))
    (F := fun (k : ℕ) (p : ℝ × ℝ) => if p.1 ^ 2 + p.2 ≤ t then
      (lam * p.1) ^ (2 * k) / (2 * k)! * (4 * k) - (p.1 ^ 2 + p.2) * ((lam * p.1) ^ (2 * k) / (2 * k)!) else 0)
    (f := fun p => if p.1 ^ 2 + p.2 ≤ t then 2 * (lam * p.1) * Real.sinh (lam * p.1)
        - (p.1 ^ 2 + p.2) * Real.cosh (lam * p.1) else 0)
    (fun k _ => (|lam| * √t) ^ (2 * k) / (2 * k)! * (4 * k) + t * ((|lam| * √t) ^ (2 * k) / (2 * k)!))
    (fun k => (hmeas _ (by fun_prop)).aestronglyMeasurable) (fun k => ?_)
    (ae_of_all _ fun p => ((hasSum_sinh' _).add ((Real.hasSum_cosh _).mul_left t)).summable)
    (integrable_const _) (ae_of_all _ fun p => ?_)
  · rw [← key.tsum_eq, egf]
    refine tsum_congr fun k => ?_
    have int1 : Integrable (fun p : ℝ × ℝ => if p.1 ^ 2 + p.2 ≤ t then p.1 ^ (2 * k) else 0)
        ((gaussianReal 0 1).prod (chiSq n)) := by
      refine Integrable.of_bound (hmeas _ (by fun_prop)).aestronglyMeasurable (√t ^ (2 * k)) ?_
      filter_upwards [ae_snd_nonneg hn] with p hp
      split_ifs with h
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hu p hp h) _
      · simp only [norm_zero]; positivity
    have int2 : Integrable (fun p : ℝ × ℝ => if p.1 ^ 2 + p.2 ≤ t then p.1 ^ (2 * k) * (p.1 ^ 2 + p.2) else 0)
        ((gaussianReal 0 1).prod (chiSq n)) := by
      refine Integrable.of_bound (hmeas _ (by fun_prop)).aestronglyMeasurable (√t ^ (2 * k) * t) ?_
      filter_upwards [ae_snd_nonneg hn] with p hp
      split_ifs with h
      · rw [norm_mul, norm_pow]
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu p hp h) _) ?_ (norm_nonneg _) (by positivity)
        rw [Real.norm_of_nonneg (by positivity)]; exact h
      · simp only [norm_zero]; positivity
    have e : (fun p : ℝ × ℝ => if p.1 ^ 2 + p.2 ≤ t then
        (lam * p.1) ^ (2 * k) / (2 * k)! * (4 * k) - (p.1 ^ 2 + p.2) * ((lam * p.1) ^ (2 * k) / (2 * k)!) else 0)
        = fun p => (lam ^ (2 * k) / (2 * k)! * (4 * k)) * (if p.1 ^ 2 + p.2 ≤ t then p.1 ^ (2 * k) else 0)
          - lam ^ (2 * k) / (2 * k)! * (if p.1 ^ 2 + p.2 ≤ t then p.1 ^ (2 * k) * (p.1 ^ 2 + p.2) else 0) := by
      ext p; split_ifs
      · rw [mul_pow]; ring
      · ring
    rw [e, integral_sub (int1.const_mul _) (int2.const_mul _), integral_const_mul, integral_const_mul,
      mom1 hn, mom2 hn, ct]
    have hfac : ((2 * k)! : ℝ) = 2 ^ k * k ! * ((2 * k - 1)‼ : ℕ) := by
      rcases k with _ | k
      · simp
      · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
          show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul]
        push_cast; rfl
    have hd : (0:ℝ) < ((2 * k - 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
    rw [hfac, div_pow, ← pow_mul]
    field_simp
  · filter_upwards [ae_snd_nonneg hn] with p hp
    split_ifs with h
    · have h1 : |lam * p.1| ≤ |lam| * √t := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu p hp h) (abs_nonneg _)
      have h2 : (lam * p.1) ^ (2 * k) ≤ (|lam| * √t) ^ (2 * k) := by
        calc _ ≤ |(lam * p.1) ^ (2 * k)| := le_abs_self _
          _ = |lam * p.1| ^ (2 * k) := abs_pow _ _
          _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 _
      have h3 : 0 ≤ (lam * p.1) ^ (2 * k) := by rw [pow_mul]; positivity
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      gcongr
    · simp only [norm_zero]; positivity
  · split_ifs
    · exact (hasSum_sinh' _).sub ((Real.hasSum_cosh _).mul_left _)
    · exact hasSum_zero

end fixed

/-! ### Integration over the threshold -/

lemma ct_bound {s : ℝ} (hs : 1 / 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : |ct s k t| ≤ 4 * t := by
  have hs0 : 0 < s := by linarith
  have h1 : 2 * (s + k) * F (s + k + 1) t ≤ t := by
    refine (F_succ_le (by positivity) ht).trans ?_
    exact mul_le_of_le_one_right ht (F_le_one (by positivity) t)
  have h1' : 0 ≤ 2 * (s + k) * F (s + k + 1) t := mul_nonneg (by positivity) (F_nonneg _ _)
  have h2 : 4 * k * F (s + k) t ≤ 4 * t := by
    rcases k with _ | k
    · simpa using ht
    · have hr : 0 < s + k := by positivity
      have h := F_succ_le hr ht
      have h3 := mul_le_of_le_one_right ht (F_le_one hr t)
      have h4 := F_nonneg (s + k + 1) t
      push_cast
      rw [← add_assoc]
      have : 4 * ((k:ℝ) + 1) ≤ 4 * (2 * (s + k)) := by
        have := Nat.cast_nonneg (α := ℝ) k; linarith
      nlinarith
  have h2' : 0 ≤ 4 * k * F (s + k) t := mul_nonneg (by positivity) (F_nonneg _ _)
  rw [ct, abs_le]
  constructor <;> linarith

lemma tendsto_F {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ => F (s + k) t) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (g := fun k : ℕ => t / 2 / (s + k)) (fun k => F_nonneg _ _) (fun k => ?_) ?_
  · have hr : 0 < s + k := by positivity
    have := (F_succ_le hr ht).trans (mul_le_of_le_one_right ht (F_le_one hr t))
    rw [le_div_iff₀ hr]
    push_cast
    rw [← add_assoc]
    linarith
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

lemma g_bound {lam t : ℝ} (ht : 0 ≤ t) {p : ℝ × ℝ} (hp : 0 ≤ p.2) : ‖g lam t p‖ ≤ 2 * p.1 ^ 2 + 2 * t := by
  unfold g
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (p.1 + lam), sq_nonneg (2 * p.1 + lam), sq_nonneg p.1, sq_nonneg lam]
  · simp only [norm_zero]; positivity

lemma measurable_g (lam : ℝ) : Measurable fun z : (ℝ × ℝ) × ℝ => g lam z.2 z.1 := by
  unfold g
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

/-- The theorem for a general law `τ` of the threshold `α l V`. The last four assumptions are the
only properties of this law that Section 3 of the proof uses. -/
theorem core {n : ℝ} (hn : 0 ≤ n) {s : ℝ} (hsn : s = (n + 1) / 2) {τ : Measure ℝ} [IsProbabilityMeasure τ]
    (h0 : ∀ᵐ t ∂τ, 0 ≤ t) (hi : Integrable (fun t => t) τ) {q : ℕ → ℝ}
    (hD : ∀ k : ℕ, 0 < ∫ t, dd (s + k) t ∂τ)
    (hDq : ∀ k : ℕ, ∫ t, dd (s + (k + 1 : ℕ)) t ∂τ = q k * ∫ t, dd (s + k) t ∂τ)
    (h1 : ∀ k j : ℕ, (s + k + 1) * q (k + 1 + j) < (s + k + 2) * q (k + 1))
    (h2 : ∀ k : ℕ, k * ((s + k + 2) * q (k + 1)) < (k + 1) * ((s + k + 1) * q k))
    {R : ℝ → ℝ} (hR : ∀ lam, R lam = ∫ z, g lam z.2 z.1 ∂(((gaussianReal 0 1).prod (chiSq n)).prod τ)) :
    ∃ lam₀ > 0, StrictMonoOn R (Icc 0 lam₀) ∧ StrictAntiOn R (Ici lam₀) ∧ R 0 < 0 ∧
      Tendsto R atTop (𝓝 0) ∧ ∀ lam ≥ lam₀, 0 < R lam := by
  have := isProbabilityMeasure_chiSq hn
  have hs : 1 / 2 ≤ s := by rw [hsn]; linarith
  have hs0 : 0 < s := by linarith
  have hFi (k : ℕ) : Integrable (F (s + k)) τ :=
    Integrable.of_bound (measurable_F (by positivity)).aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (F_nonneg _ _)]; exact F_le_one (by positivity) t)
  have hFi' (k : ℕ) : Integrable (F (s + k + 1)) τ := by
    have := hFi (k + 1); push_cast at this; rwa [← add_assoc] at this
  set A : ℕ → ℝ := fun k => ∫ t, F (s + k) t ∂τ with hA
  have hA1 (k : ℕ) : A (k + 1) = ∫ t, F (s + k + 1) t ∂τ := by
    simp only [hA]; push_cast; rw [← add_assoc]
  set c : ℕ → ℝ := fun k => ∫ t, ct s k t ∂τ with hcdef
  have hc (k : ℕ) : c k = 4 * k * A k - 2 * (s + k) * A (k + 1) := by
    rw [hA1]
    simp only [hcdef, hA, ct]
    rw [integral_sub ((hFi k).const_mul _) ((hFi' k).const_mul _), integral_const_mul, integral_const_mul]
  have hcB (k : ℕ) : |c k| ≤ ∫ t, 4 * t ∂τ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.const_mul 4) ?_
    filter_upwards [h0] with t ht using ct_bound hs ht k
  -- the numbers rise and then fall
  have hpat := sign_pattern hs0 (A := A) (D := fun k => ∫ t, dd (s + k) t ∂τ) (q := q) (c := c) hD
    (fun k => by
      rw [hA1]
      simp only [hA]
      rw [← integral_sub (hFi k) (hFi' k)]
      refine integral_congr_ae ?_
      filter_upwards [h0] with t ht using F_sub (by positivity) ht)
    hDq h1 h2 (by
      have hlim : Tendsto (fun k : ℕ => ∫ t, t * F (s + k) t ∂τ) atTop (𝓝 (∫ _, 0 ∂τ)) := by
        refine tendsto_integral_of_dominated_convergence (fun t => |t|)
          (fun k => (measurable_id.mul (measurable_F (by positivity))).aestronglyMeasurable) hi.abs
          (fun k => ae_of_all _ fun t => ?_) ?_
        · rw [norm_mul, Real.norm_of_nonneg (F_nonneg _ _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (F_le_one (by positivity) t)
        · filter_upwards [h0] with t ht
          simpa using (tendsto_F hs0 ht).const_mul t
      rw [integral_zero] at hlim
      refine squeeze_zero (fun k => ?_) (fun k => ?_) hlim
      · rw [hA1]; exact mul_nonneg (by positivity) (integral_nonneg fun t => F_nonneg _ _)
      · rw [hA1, ← integral_const_mul]
        refine integral_mono_ae ((hFi' k).const_mul _) ?_ ?_
        · refine hi.abs.mono' (measurable_id.mul (measurable_F (by positivity))).aestronglyMeasurable
            (ae_of_all _ fun t => ?_)
          rw [norm_mul, Real.norm_of_nonneg (F_nonneg _ _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (F_le_one (by positivity) t)
        · filter_upwards [h0] with t ht
          have := F_succ_le (show 0 < s + k by positivity) ht
          have h3 : 0 ≤ (s + k) * F (s + k + 1) t := mul_nonneg (by positivity) (F_nonneg _ _)
          linarith) hc
  obtain ⟨hd0, K, hK, hle, hgt⟩ := hpat
  obtain ⟨x₀, hx₀, hmono, hanti⟩ := poisson_unimodal hcB hK hd0 hle hgt
  -- domination
  have hz : ∀ᵐ z ∂(((gaussianReal 0 1).prod (chiSq n)).prod τ), 0 ≤ z.1.2 ∧ 0 ≤ z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_snd_nonneg hn)).and (Measure.quasiMeasurePreserving_snd.ae h0)
  have hdom : Integrable (fun z : (ℝ × ℝ) × ℝ => 2 * z.1.1 ^ 2 + 2 * z.2)
      (((gaussianReal 0 1).prod (chiSq n)).prod τ) := by
    have hsq : Integrable (fun u : ℝ => u ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact (((hsq.comp_fst (chiSq n)).comp_fst τ).const_mul 2).add ((hi.comp_snd _).const_mul 2)
  -- the series
  have hser (lam : ℝ) : R lam = Real.exp (-(lam ^ 2 / 2)) * egf c (lam ^ 2 / 2) := by
    rw [hR, integral_prod_symm]
    swap
    · refine hdom.mono' (measurable_g lam).aestronglyMeasurable ?_
      filter_upwards [hz] with z hz using g_bound hz.2 hz.1
    have e : ∀ᵐ t ∂τ, ∫ p, g lam t p ∂((gaussianReal 0 1).prod (chiSq n))
        = Real.exp (-(lam ^ 2 / 2)) * egf (fun k => ct s k t) (lam ^ 2 / 2) := by
      filter_upwards [h0] with t ht
      rw [risk_fixed hn ht, hsn]
    rw [integral_congr_ae e, integral_const_mul]
    congr 1
    have hx : 0 ≤ lam ^ 2 / 2 := by positivity
    have key := hasSum_integral_of_dominated_convergence (μ := τ)
      (F := fun (k : ℕ) t => ct s k t * ((lam ^ 2 / 2) ^ k / k !))
      (f := fun t => egf (fun k => ct s k t) (lam ^ 2 / 2))
      (fun k t => 4 * t * ((lam ^ 2 / 2) ^ k / k !))
      (fun k => ?_) (fun k => ?_) (ae_of_all _ fun t => (Real.summable_pow_div_factorial _).mul_left _) ?_ ?_
    · rw [← key.tsum_eq, egf]
      exact tsum_congr fun k => integral_mul_const _ _
    · refine (Measurable.mul_const ?_ _).aestronglyMeasurable
      unfold ct
      exact ((measurable_F (by positivity)).const_mul _).sub ((measurable_F (by positivity)).const_mul _)
    · filter_upwards [h0] with t ht
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (lam ^ 2 / 2) ^ k / (k ! : ℝ) by positivity)]
      exact mul_le_mul_of_nonneg_right (ct_bound hs ht k) (by positivity)
    · simp_rw [tsum_mul_left]
      exact (hi.const_mul 4).mul_const _
    · filter_upwards [h0] with t ht
      exact (summable_egf (ct_bound hs ht) _).hasSum
  have hsq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a ^ 2 / 2 < b ^ 2 / 2 := by nlinarith
  have hsq' {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 / 2 ≤ b ^ 2 / 2 := by nlinarith
  have hroot : √(2 * x₀) ^ 2 / 2 = x₀ := by rw [Real.sq_sqrt (by positivity)]; ring
  have hroot0 : 0 < √(2 * x₀) := by positivity
  have hantiR : StrictAntiOn R (Ici √(2 * x₀)) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := hroot0.le.trans ha
    rw [hser, hser]
    exact hanti (by rw [mem_Ici, ← hroot]; exact hsq' hroot0.le ha)
      (by rw [mem_Ici, ← hroot]; exact hsq' hroot0.le hb) (hsq ha0 hab)
  have hlimR : Tendsto R atTop (𝓝 0) := by
    have : Tendsto R atTop (𝓝 (∫ _, 0 ∂(((gaussianReal 0 1).prod (chiSq n)).prod τ))) := by
      rw [show R = fun lam => ∫ z, g lam z.2 z.1 ∂(((gaussianReal 0 1).prod (chiSq n)).prod τ) from funext hR]
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun lam => (measurable_g lam).aestronglyMeasurable)
        (Eventually.of_forall fun lam => ?_) hdom ?_
      · filter_upwards [hz] with z hz using g_bound hz.2 hz.1
      · filter_upwards [hz] with z hz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (|z.1.1| + z.2 + 1)] with lam hlam
        have h3 := neg_abs_le z.1.1
        have h4 : z.2 + 1 < z.1.1 + lam := by linarith
        rw [g, if_neg]
        have := hz.1; have := hz.2
        nlinarith
    simpa using this
  refine ⟨√(2 * x₀), hroot0, ?_, hantiR, ?_, hlimR, ?_⟩
  · intro a ha b hb hab
    rw [hser, hser]
    refine hmono ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ (hsq ha.1 hab)
    · rw [← hroot]; exact hsq' ha.1 ha.2
    · rw [← hroot]; exact hsq' hb.1 hb.2
  · have hA1pos : 0 < A 1 := by
      have h3 := hD 1
      have h4 : A 1 - A 2 = ∫ t, dd (s + (1:ℕ)) t ∂τ := by
        rw [hA1 1, ← integral_sub (hFi 1) (hFi' 1)]
        refine integral_congr_ae ?_
        filter_upwards [h0] with t ht using F_sub (by positivity) ht
      have h5 : 0 ≤ A 2 := integral_nonneg fun t => F_nonneg _ _
      linarith
    rw [hser, egf, tsum_eq_single 0 (fun k hk => by simp [hk]), hc]
    simp only [Nat.cast_zero, zero_add]
    norm_num
    positivity
  · intro lam hlam
    have h3 : R (lam + 1) < R lam := hantiR hlam (by exact le_trans hlam (by linarith)) (by linarith)
    refine lt_of_le_of_lt ?_ h3
    refine le_of_tendsto hlimR ?_
    filter_upwards [eventually_ge_atTop (lam + 1)] with x hx
    exact hantiR.antitoneOn (le_trans hlam (by linarith)) (le_trans hlam (by linarith)) hx

/-! ### The two laws of the threshold -/

lemma dd_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ dd r t := by
  have := Real.Gamma_pos_of_pos (show 0 < r + 1 by linarith)
  unfold dd; positivity

lemma measurable_dd (r : ℝ) : Measurable (dd r) := by unfold dd; fun_prop

lemma integral_gamma {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ x → 0 ≤ f x) :
    ∫ x, f x ∂gammaMeasure b (1 / 2) = ∫ x in Ioi 0, gd b x * f x := by
  have hm : Measurable fun x => gd b x * f x := (measurable_gd b).mul hf
  rw [integral_eq_lintegral_of_nonneg_ae _ hf.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae _
    hm.aestronglyMeasurable, lintegral_gamma _ hf.ennreal_ofReal]
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    exact (ENNReal.ofReal_mul (gd_nonneg hb (le_of_lt hx))).symm
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (gd_nonneg hb (le_of_lt hx)) (h0 x (le_of_lt hx))
  · filter_upwards [gamma_nonneg b] with x hx using h0 x hx

/-- formula (5) of the proof -/
lemma integral_dd_gamma {b ρ r : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hr : 0 < r) :
    ∫ x, dd r (ρ * x) ∂gammaMeasure b (1 / 2)
      = (1 / 2) ^ b / Real.Gamma b * (ρ / 2) ^ r / Real.Gamma (r + 1)
        * ((1 / ((1 + ρ) / 2)) ^ (b + r) * Real.Gamma (b + r)) := by
  rw [integral_gamma hb (f := fun x => dd r (ρ * x)) ((measurable_dd r).comp (measurable_const_mul ρ))
      (fun x hx => dd_nonneg hr (by positivity)),
    ← Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < b + r) (by positivity), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  simp only [gd, dd]
  have e1 : (ρ * x / 2) ^ r = (ρ / 2) ^ r * x ^ r := by
    rw [← Real.mul_rpow (by positivity) hx.le]; congr 1; ring
  have e2 : x ^ (b + r - 1) = x ^ (b - 1) * x ^ r := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have e3 : Real.exp (-((1 + ρ) / 2 * x)) = Real.exp (-(x / 2)) * Real.exp (-(ρ * x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, e3]; ring

lemma integrable_id_gamma {b : ℝ} (hb : 0 < b) : Integrable (fun x => x) (gammaMeasure b (1 / 2)) := by
  have := isProbabilityMeasure_gammaMeasure (show 0 < b + 1 by linarith) (show (0:ℝ) < 1 / 2 by norm_num)
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (gamma_nonneg b)]
  have h := lintegral_gamma_mul hb (f := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h
  rw [h]
  finiteness

/-- the two cases of the variance estimate: `ν V` is chi-square with `ν` degrees of freedom, or `V = 1` -/
def VarianceLaw (τ : Measure ℝ) (a : ℝ) : Prop :=
  (∃ ν > 0, τ = (chiSq ν).map fun x => a * (x / ν)) ∨ τ = Measure.dirac a

theorem core_cases {n : ℝ} (hn : 0 ≤ n) {τ : Measure ℝ} {a : ℝ} (ha : 0 < a) (hτ : VarianceLaw τ a)
    {R : ℝ → ℝ} (hR : ∀ lam, R lam = ∫ z, g lam z.2 z.1 ∂(((gaussianReal 0 1).prod (chiSq n)).prod τ)) :
    ∃ lam₀ > 0, StrictMonoOn R (Icc 0 lam₀) ∧ StrictAntiOn R (Ici lam₀) ∧ R 0 < 0 ∧
      Tendsto R atTop (𝓝 0) ∧ ∀ lam ≥ lam₀, 0 < R lam := by
  set s := (n + 1) / 2 with hs
  have hs0 : 0 < s := by positivity
  rcases hτ with ⟨ν, hν, rfl⟩ | rfl
  · set b := ν / 2 with hb
    have hb0 : 0 < b := by positivity
    set ρ := a / ν with hρ
    have hρ0 : 0 < ρ := by positivity
    have e : (chiSq ν).map (fun x => a * (x / ν)) = (gammaMeasure b (1 / 2)).map (fun x => ρ * x) := by
      rw [chiSq, if_neg hν.ne']; congr 1; ext x; rw [hρ]; ring
    rw [e] at hR
    have := isProbabilityMeasure_gammaMeasure hb0 (show (0:ℝ) < 1 / 2 by norm_num)
    have := Measure.isProbabilityMeasure_map (μ := gammaMeasure b (1 / 2))
      (measurable_const_mul ρ).aemeasurable
    have hint (r : ℝ) (hr : 0 < r) : ∫ t, dd r t ∂((gammaMeasure b (1 / 2)).map fun x => ρ * x)
        = (1 / 2) ^ b / Real.Gamma b * (ρ / 2) ^ r / Real.Gamma (r + 1)
          * ((1 / ((1 + ρ) / 2)) ^ (b + r) * Real.Gamma (b + r)) := by
      rw [integral_map (by fun_prop) (measurable_dd r).aestronglyMeasurable, integral_dd_gamma hb0 hρ0 hr]
    set y := ρ / (1 + ρ) with hy
    have hy0 : 0 < y := by positivity
    have hGb := Real.Gamma_pos_of_pos hb0
    refine core hn hs ?_ ?_ (q := fun k => y * (s + k + b) / (s + k + 1)) (fun k => ?_) (fun k => ?_)
      (fun k j => ?_) (fun k => ?_) hR
    · refine (ae_map_iff (by fun_prop) (by measurability)).2 ?_
      filter_upwards [gamma_nonneg b] with x hx
      positivity
    · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
      exact (integrable_id_gamma hb0).const_mul ρ
    · have := Real.Gamma_pos_of_pos (show 0 < s + k + 1 by positivity)
      have := Real.Gamma_pos_of_pos (show 0 < b + (s + k) by positivity)
      rw [hint _ (by positivity)]
      positivity
    · have h3 := Real.Gamma_pos_of_pos (show 0 < s + k + 1 by positivity)
      have h4 := Real.Gamma_pos_of_pos (show 0 < b + (s + k) by positivity)
      rw [hint _ (by positivity), hint _ (by positivity)]
      push_cast
      rw [← add_assoc s, ← add_assoc b (s + k), Real.Gamma_add_one (by positivity : s + k + 1 ≠ 0),
        Real.Gamma_add_one (by positivity : b + (s + k) ≠ 0), Real.rpow_add_one (by positivity),
        Real.rpow_add_one (by positivity), hy]
      field_simp
      ring
    · push_cast
      have h5 : (0:ℝ) < s + (k + 1 + j) + 1 := by positivity
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ h5 (by positivity), ← sub_pos]
      have h6 : (s + k + 2) * (y * (s + (k + 1) + b)) * (s + (k + 1 + j) + 1)
          - (s + k + 1) * (y * (s + (k + 1 + j) + b)) * (s + (k + 1) + 1)
          = y * (s + k + 2) * ((s + k + 1) + b * (j + 1)) := by ring
      rw [h6]; positivity
    · push_cast
      have e1 : (s + k + 2) * (y * (s + (k + 1) + b) / (s + (k + 1) + 1)) = y * (s + (k + 1) + b) := by
        field_simp; ring
      have e2 : (s + k + 1) * (y * (s + k + b) / (s + k + 1)) = y * (s + k + b) := by
        field_simp
      rw [e1, e2, ← sub_pos]
      have h6 : (k + 1) * (y * (s + k + b)) - k * (y * (s + (k + 1) + b)) = y * (s + b) := by ring
      rw [h6]; positivity
  · refine core hn hs ?_ ?_ (q := fun k => a / 2 / (s + k + 1)) (fun k => ?_) (fun k => ?_)
      (fun k j => ?_) (fun k => ?_) hR
    · simp [ha.le]
    · exact integrable_dirac (by simp)
    · have := Real.Gamma_pos_of_pos (show 0 < s + k + 1 by positivity)
      rw [integral_dirac, dd]; positivity
    · have := Real.Gamma_pos_of_pos (show 0 < s + k + 1 by positivity)
      rw [integral_dirac, integral_dirac, dd, dd]
      push_cast
      rw [← add_assoc, Real.Gamma_add_one (by positivity : s + k + 1 ≠ 0), Real.rpow_add_one (by positivity)]
      field_simp
    · push_cast
      have h5 : (0:ℝ) < s + (k + 1 + j) + 1 := by positivity
      rw [← mul_div_assoc (s + k + 1), ← mul_div_assoc (s + k + 2), div_lt_div_iff₀ h5 (by positivity), ← sub_pos]
      have h6 : (s + k + 2) * (a / 2) * (s + (k + 1 + j) + 1) - (s + k + 1) * (a / 2) * (s + (k + 1) + 1)
          = a / 2 * (s + k + 2) * (j + 1) := by ring
      rw [h6]; positivity
    · push_cast
      have e1 : (s + k + 2) * (a / 2 / (s + (k + 1) + 1)) = a / 2 := by field_simp; ring
      have e2 : (s + k + 1) * (a / 2 / (s + k + 1)) = a / 2 := by field_simp
      rw [e1, e2]; linarith

/-! ### The statement for random variables -/

/-- The function `h(λ, α; l, ν)` of Venter and Steel (1992), definition (3.8):
`h = (1 / l) E (λ² - U² - W) I[(U + λ)² + W ≤ α l V]`. -/
noncomputable def h {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U W V : Ω → ℝ) (l : ℕ) (α lam : ℝ) : ℝ :=
  1 / l * ∫ ω, (if (U ω + lam) ^ 2 + W ω ≤ α * l * V ω then lam ^ 2 - U ω ^ 2 - W ω else 0) ∂P

/-- **Theorem.** Let `U` be standard normal, let `W` be chi-square with `l - 1` degrees of freedom, and let
`ν V` be chi-square with `ν` degrees of freedom for a real number `ν > 0`, or `V = 1` (the case `ν = ∞`).
Let the three variables be independent. Then for every `l ≥ 1` and `α > 0` the function `h` of definition
(3.8) increases strictly up to a point `lamStar > 0` and decreases strictly after it. Further `h 0 < 0`,
`h` tends to `0` at infinity, and `h` is positive from `lamStar` on. -/
theorem pretest_risk_unimodal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : ℕ} (hl : 1 ≤ l) {α : ℝ} (hα : 0 < α) {U W V : Ω → ℝ}
    (hU : HasLaw U (gaussianReal 0 1) P) (hW : HasLaw W (chiSq (l - 1)) P)
    (hV : (∃ ν : ℝ, 0 < ν ∧ HasLaw (fun ω => ν * V ω) (chiSq ν) P) ∨ ∀ᵐ ω ∂P, V ω = 1)
    (hind : iIndepFun ![U, W, V] P) :
    ∃ lamStar > 0, StrictMonoOn (h P U W V l α) (Icc 0 lamStar) ∧ StrictAntiOn (h P U W V l α) (Ici lamStar) ∧
      h P U W V l α 0 < 0 ∧ Tendsto (h P U W V l α) atTop (𝓝 0) ∧ ∀ lam ≥ lamStar, 0 < h P U W V l α lam := by
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  have hn : (0:ℝ) ≤ l - 1 := by have : (1:ℝ) ≤ l := by exact_mod_cast hl
                                linarith
  have ha : 0 < α * l := by positivity
  have hVm : AEMeasurable V P := by
    rcases hV with ⟨ν, hν, hV⟩ | hV
    · refine (hV.aemeasurable.const_mul ν⁻¹).congr (ae_of_all _ fun ω => ?_)
      simp only; field_simp
    · exact aemeasurable_const.congr (hV.mono fun ω h => h.symm)
  have := isProbabilityMeasure_chiSq hn
  -- the joint law
  have hUW : IndepFun U W P := hind.indepFun (i := 0) (j := 1) (by decide)
  have hUWV : IndepFun (fun ω => (U ω, W ω)) V P :=
    hind.indepFun_prodMk₀ (fun i => by fin_cases i <;> simp [hU.aemeasurable, hW.aemeasurable, hVm])
      0 1 2 (by decide) (by decide)
  have hT : IndepFun (fun ω => (U ω, W ω)) (fun ω => α * l * V ω) P :=
    hUWV.comp measurable_id (measurable_const_mul (α * l))
  set τ := P.map fun ω => α * l * V ω with hτdef
  have hTm : AEMeasurable (fun ω => α * l * V ω) P := hVm.const_mul _
  have hUWm : AEMeasurable (fun ω => (U ω, W ω)) P := hU.aemeasurable.prodMk hW.aemeasurable
  have hjoint : P.map (fun ω => ((U ω, W ω), α * l * V ω)) = ((gaussianReal 0 1).prod (chiSq (l - 1))).prod τ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hUWm hTm).1 hT,
      (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable).1 hUW, hU.map_eq, hW.map_eq]
  have hτ : VarianceLaw τ (α * l) := by
    rcases hV with ⟨ν, hν, hV⟩ | hV
    · refine Or.inl ⟨ν, hν, ?_⟩
      rw [← hV.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hV.aemeasurable, hτdef]
      congr 1; ext ω; simp only [Function.comp]; field_simp
    · refine Or.inr ?_
      rw [hτdef, Measure.map_congr (g := fun _ => α * l) (hV.mono fun ω h => by simp [h]), Measure.map_const]
      simp
  obtain ⟨x, hx, h1, h2, h3, h4, h5⟩ := core_cases hn ha hτ
    (R := fun lam => ∫ ω, g lam (α * l * V ω) (U ω, W ω) ∂P) (fun lam => by
      rw [← hjoint, integral_map (hUWm.prodMk hTm) (measurable_g lam).aestronglyMeasurable])
  have hh : h P U W V l α = fun lam => 1 / l * ∫ ω, g lam (α * l * V ω) (U ω, W ω) ∂P := rfl
  have hl1 : (0:ℝ) < 1 / l := by positivity
  rw [hh]
  refine ⟨x, hx, fun a ha b hb hab => mul_lt_mul_of_pos_left (h1 ha hb hab) hl1,
    fun a ha b hb hab => mul_lt_mul_of_pos_left (h2 ha hb hab) hl1, mul_neg_of_pos_of_neg hl1 h3, ?_,
    fun lam hlam => mul_pos hl1 (h5 lam hlam)⟩
  simpa using h4.const_mul (1 / (l:ℝ))

/-! ### Two checks of the definitions -/

/-- `chiSq n` is the law of the sum of the squares of `n` independent standard normal variables. -/
theorem hasLaw_chiSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    {Z : ℕ → Ω → ℝ} (hZm : ∀ i, Measurable (Z i)) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (hind : iIndepFun Z P) : HasLaw (fun ω => ∑ i ∈ Finset.range n, Z i ω ^ 2) (chiSq n) P := by
  have hsq : (gaussianReal 0 1).map (fun u : ℝ => u ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (by fun_prop)]
    simpa using lintegral_gauss_sq 0 hf
  induction n with
  | zero =>
    refine ⟨by fun_prop, ?_⟩
    simp [chiSq, Measure.map_const]
  | succ n ih =>
    refine ⟨by fun_prop, ?_⟩
    have hi : IndepFun (fun ω => Z n ω ^ 2) (fun ω => ∑ i ∈ Finset.range n, Z i ω ^ 2) P := by
      have h1 := (hind.indepFun_finset (Finset.range n) {n} (by simp) hZm).symm
      have h2 := h1.comp
        (show Measurable fun f : ({n} : Finset ℕ) → ℝ => f ⟨n, by simp⟩ ^ 2 by fun_prop)
        (show Measurable fun f : Finset.range n → ℝ => ∑ i, f i ^ 2 by fun_prop)
      have h3 : (fun ω => ∑ i ∈ Finset.range n, Z i ω ^ 2) = fun ω => ∑ i : Finset.range n, Z i ω ^ 2 :=
        funext fun ω => (Finset.sum_coe_sort (Finset.range n) fun i => Z i ω ^ 2).symm
      rw [h3]
      exact h2
    have e : (fun ω => ∑ i ∈ Finset.range (n + 1), Z i ω ^ 2)
        = (fun ω => Z n ω ^ 2) + fun ω => ∑ i ∈ Finset.range n, Z i ω ^ 2 := by
      ext ω; rw [Finset.sum_range_succ, Pi.add_apply, add_comm]
    have e2 : P.map (fun ω => Z n ω ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
      rw [← hsq, ← (hZ n).map_eq, Measure.map_map (by fun_prop) (hZm n)]; rfl
    rw [e, hi.map_add_eq_map_conv_map (by fun_prop) (by fun_prop), ih.map_eq, e2,
      gamma_conv_chiSq (by norm_num) (Nat.cast_nonneg n), chiSq, if_neg (by positivity)]
    congr 1; push_cast; ring

/-- Random variables with the assumed properties exist, for every `l ≥ 1` and every law of `V`. -/
theorem exists_variables {l : ℕ} (hl : 1 ≤ l) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ (P : Measure (Fin 3 → ℝ)) (U W V : (Fin 3 → ℝ) → ℝ), IsProbabilityMeasure P ∧
      HasLaw U (gaussianReal 0 1) P ∧ HasLaw W (chiSq (l - 1)) P ∧ HasLaw V μ P ∧ iIndepFun ![U, W, V] P := by
  have := isProbabilityMeasure_chiSq (n := (l:ℝ) - 1) (by have : (1:ℝ) ≤ l := by exact_mod_cast hl
                                                          linarith)
  let m : Fin 3 → Measure ℝ := ![gaussianReal 0 1, chiSq (l - 1), μ]
  have hm : ∀ i, IsProbabilityMeasure (m i) := by
    intro i
    fin_cases i
    · exact inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
    · exact this
    · exact inferInstanceAs (IsProbabilityMeasure μ)
  refine ⟨Measure.pi m, fun x => x 0, fun x => x 1, fun x => x 2, inferInstance,
    (measurePreserving_eval m 0).hasLaw, (measurePreserving_eval m 1).hasLaw, (measurePreserving_eval m 2).hasLaw, ?_⟩
  have h1 := iIndepFun_pi (μ := m) (X := fun _ x => x) (fun i => aemeasurable_id)
  convert h1 using 1
  ext i x; fin_cases i <;> rfl

#print axioms pretest_risk_unimodal
#print axioms hasLaw_chiSq
#print axioms exists_variables
end PretestRisk
