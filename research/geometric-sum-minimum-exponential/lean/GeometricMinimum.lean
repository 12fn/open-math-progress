import Mathlib

/-!
# Geometric sum and minimum characterise the exponential law

`X₁, X₂, …` are independent with the same law on `[0, ∞)`, not almost surely 0. `ν` is independent of
them and geometric: `P(ν = k) = p (1 - p)^(k-1)` for `k = 1, 2, …`, with `0 < p < 1`. Let `n ≥ 1`.
If `p (X₁ + … + X_ν)` and `n min(X₁, …, X_n)` have the same law, then the `X_i` are exponential.

* `geometric_sum_minimum`: this theorem, for random variables.
* `geometric_sum_minimum_converse`: exponential `X_i` have the property.
* `exponential_of_geomSum`, `geomSum_expMeasure`: the same two statements for laws. `convPow` and
  `geomSum` are the laws of `X₁ + … + X_k` and `X₁ + … + X_ν`.

The proof uses the tail `K(y) = P(S_ν > y)` only through the equation of the first term,
`K(y) = p P(X > y) + (1 - p) E K(y - X)` (`Renewal`, `geomSum_renewal`), and a maximum principle for
this equation (`max_principle`).
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace GeometricMinimum

/-! ## 1. The equation of the first term, and a maximum principle -/

/-- `K` is non-increasing, equal to 1 on the negative numbers, non-negative, and solves
`K(y) = p μ(y, ∞) + (1 - p) ∫ K(y - t) dμ(t)` for `y ≥ 0`. The tail of the geometric sum does. -/
structure Renewal (μ : Measure ℝ) (p : ℝ) (K : ℝ → ℝ) : Prop where
  anti : Antitone K
  one : ∀ y < 0, K y = 1
  nonneg : ∀ y, 0 ≤ K y
  eq : ∀ y, 0 ≤ y → K y = p * μ.real (Ioi y) + (1 - p) * ∫ t, K (y - t) ∂μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {K : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
lemma Renewal.le_one (h : Renewal μ p K) (y : ℝ) : K y ≤ 1 := by
  rw [← h.one (min y (-1)) (by simp)]
  exact h.anti (min_le_left _ _)

lemma integrable_shift (hK : Antitone K) (h0 : ∀ y, 0 ≤ K y) (h1 : ∀ y, K y ≤ 1) (y : ℝ) :
    Integrable (fun t => K (y - t)) μ := by
  have hm : Monotone fun t => K (y - t) := fun a b hab => hK (by linarith)
  refine Integrable.of_bound hm.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
  exact h1 _

lemma Renewal.integrable (h : Renewal μ p K) (y : ℝ) : Integrable (fun t => K (y - t)) μ :=
  integrable_shift h.anti h.nonneg h.le_one y

lemma tail_anti : Antitone fun x => μ.real (Ioi x) :=
  fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)

omit [IsProbabilityMeasure μ] in
lemma integral_tail (x : ℝ) : ∫ t, (Ioi x).indicator (fun _ => (1 : ℝ)) t ∂μ = μ.real (Ioi x) := by
  rw [integral_indicator measurableSet_Ioi]; simp

lemma integrable_tail (x : ℝ) : Integrable ((Ioi x).indicator (fun _ => (1 : ℝ))) μ :=
  (integrable_const 1).indicator measurableSet_Ioi

/-- If every upper bound `M ≥ 0` of `D` can be improved to `q M`, then `D ≤ 0`. -/
lemma max_principle {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {D : ℝ → ℝ}
    (h : ∀ M, 0 ≤ M → (∀ x, D x ≤ M) → ∀ x, D x ≤ q * M) (hB : ∀ x, D x ≤ B) (x : ℝ) :
    D x ≤ 0 := by
  have h1 : ∀ m : ℕ, ∀ x, D x ≤ q ^ m * max B 0 := by
    intro m
    induction m with
    | zero => intro x; simpa using Or.inl (hB x)
    | succ m ih =>
      intro x
      have := h _ (by positivity) ih x
      rw [pow_succ]; linarith
  have h2 : Tendsto (fun m : ℕ => q ^ m * max B 0) atTop (𝓝 (0 * max B 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
  rw [zero_mul] at h2
  exact ge_of_tendsto' h2 fun m => h1 m x

/-- Lemma 2 of the paper: `K(x + y) ≥ q K(x) K(y)`. -/
lemma Renewal.supermul (h : Renewal μ p K) (hp0 : 0 < p) (hp1 : p < 1) {y : ℝ} (hy : 0 ≤ y)
    (x : ℝ) : (1 - p) * K x * K y ≤ K (x + y) := by
  have hq : 0 < 1 - p := by linarith
  suffices H : ∀ x, (1 - p) * K x * K y - K (x + y) ≤ 0 by linarith [H x]
  refine max_principle (q := 1 - p) (B := 1) hq.le (by linarith) ?_ ?_
  · intro M hM hD x
    rcases lt_or_ge x 0 with hx | hx
    · have h1 : K y ≤ K (x + y) := h.anti (by linarith)
      rw [h.one x hx]
      nlinarith [h.nonneg y, mul_nonneg hq.le hM, mul_nonneg hp0.le (h.nonneg y)]
    · have h1 : ∫ t, (K y * ((1 - p) * K (x - t) + p * (Ioi x).indicator (fun _ => (1 : ℝ)) t) - M) ∂μ
          ≤ ∫ t, K (x + y - t) ∂μ := by
        refine integral_mono ?_ (h.integrable _) fun t => ?_
        · exact ((((h.integrable x).const_mul _).add ((integrable_tail x).const_mul _)).const_mul
            _).sub (integrable_const _)
        · simp only
          by_cases ht : x < t
          · rw [indicator_of_mem (mem_Ioi.2 ht), h.one (x - t) (by linarith)]
            have : K y ≤ K (x + y - t) := h.anti (by linarith)
            linarith
          · rw [indicator_of_notMem (by simpa using ht)]
            have := hD (x - t)
            rw [show x - t + y = x + y - t by ring] at this
            linarith
      have i1 : Integrable (fun t => (1 - p) * K (x - t)) μ := (h.integrable x).const_mul _
      have i2 : Integrable (fun t => p * (Ioi x).indicator (fun _ => (1 : ℝ)) t) μ :=
        (integrable_tail x).const_mul _
      have i3 : Integrable (fun t => K y * ((1 - p) * K (x - t) +
        p * (Ioi x).indicator (fun _ => (1 : ℝ)) t)) μ := (i1.add i2).const_mul _
      rw [integral_sub i3 (integrable_const _), integral_const_mul, integral_add i1 i2,
        integral_const_mul, integral_const_mul, integral_tail] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      have h2 := h.eq x hx
      have h3 := h.eq (x + y) (by linarith)
      have h4 : 0 ≤ p * μ.real (Ioi (x + y)) := by positivity
      rw [show (1 - p) * (∫ t, K (x - t) ∂μ) + p * μ.real (Ioi x) = K x by linarith] at h1
      have h5 := mul_le_mul_of_nonneg_left h1 hq.le
      nlinarith
  · intro x
    have a1 : (1 - p) * K x ≤ 1 := by nlinarith [h.nonneg x, h.le_one x]
    have a2 : (1 - p) * K x * K y ≤ 1 := by
      nlinarith [h.nonneg y, h.le_one y, mul_nonneg hq.le (h.nonneg x)]
    linarith [h.nonneg (x + y)]

/-- `P(S_ν ≤ y) ≥ p F(y)`. -/
lemma Renewal.upper (h : Renewal μ p K) (hp1 : p < 1) {y : ℝ} (hy : 0 ≤ y) :
    K y ≤ p * μ.real (Ioi y) + (1 - p) := by
  have : ∫ t, K (y - t) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
    integral_mono (h.integrable y) (integrable_const _) fun t => h.le_one _
  simp only [integral_const, probReal_univ, one_smul] at this
  rw [h.eq y hy]
  nlinarith

/-- `S_ν ≤ y` needs that all terms are `≤ y`. -/
lemma Renewal.lower (h : Renewal μ p K) (hμ : μ (Iio 0) = 0) (hp1 : p < 1) {y : ℝ} (hy : 0 ≤ y) :
    μ.real (Ioi y) ≤ K y * (p + (1 - p) * μ.real (Ioi y)) := by
  have h0 : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]; simpa [Iio_def] using hμ
  have h1 : ∫ t, (K y + (1 - K y) * (Ioi y).indicator (fun _ => (1 : ℝ)) t) ∂μ
      ≤ ∫ t, K (y - t) ∂μ := by
    refine integral_mono_ae ((integrable_const _).add ((integrable_tail y).const_mul _))
      (h.integrable y) ?_
    filter_upwards [h0] with t ht
    by_cases hty : y < t
    · rw [indicator_of_mem (mem_Ioi.2 hty), h.one (y - t) (by linarith)]; linarith
    · rw [indicator_of_notMem (by simpa using hty)]
      have : K y ≤ K (y - t) := h.anti (by linarith)
      linarith
  rw [integral_add (integrable_const _) ((integrable_tail y).const_mul _), integral_const_mul,
    integral_tail] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h2 := h.eq y hy
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - p)
  linarith

/-! ## 2. Comparison with an exponential law -/

/-- The tail of the exponential law with rate `a`. -/
def H (a y : ℝ) : ℝ := Real.exp (-(a * max y 0))

lemma H_anti {a : ℝ} (ha : 0 ≤ a) : Antitone (H a) := fun x y hxy => by
  unfold H
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) ha))

lemma H_nonneg (a y : ℝ) : 0 ≤ H a y := (Real.exp_pos _).le
lemma H_neg {a y : ℝ} (hy : y ≤ 0) : H a y = 1 := by simp [H, max_eq_right hy]
lemma H_pos {a y : ℝ} (hy : 0 ≤ y) : H a y = Real.exp (-(a * y)) := by simp [H, max_eq_left hy]
lemma H_le_one {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : H a y ≤ 1 := by
  unfold H; rw [Real.exp_le_one_iff]
  have := mul_nonneg ha (le_max_right y 0)
  linarith

lemma integral_density (a y z : ℝ) :
    ∫ u in (0 : ℝ)..z, a * Real.exp (-(a * (y - u))) =
      Real.exp (-(a * (y - z))) - Real.exp (-(a * y)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Real.exp (-(a * (y - u))))]
  · simp
  · intro u _
    have := ((((hasDerivAt_id u).const_sub y).const_mul a).neg).exp
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply, id]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `E H(y - X) = H(y) + ∫₀^y P(X > u) a e^(-a(y-u)) du`. -/
lemma integral_H (hμ : μ (Iio 0) = 0) {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) :
    ∫ t, H a (y - t) ∂μ =
      H a y + ∫ u in (0 : ℝ)..y, μ.real (Ioi u) * (a * Real.exp (-(a * (y - u)))) := by
  have h0 : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]; simpa [Iio_def] using hμ
  set d : ℝ → ℝ := fun u => a * Real.exp (-(a * (y - u))) with hd
  have hdc : Continuous d := by fun_prop
  have hint : Integrable (Function.uncurry fun t u => (Iio t).indicator d u)
      (μ.prod (volume.restrict (Ioc 0 y))) := by
    have hdi : Integrable d (volume.restrict (Ioc 0 y)) :=
      (hdc.integrableOn_Icc (a := 0) (b := y)).mono_set Ioc_subset_Icc_self
    refine (hdi.comp_snd μ).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have : (Function.uncurry fun t u => (Iio t).indicator d u) =
          {z : ℝ × ℝ | z.2 < z.1}.indicator (fun z => d z.2) := by
        ext z; simp [Function.uncurry, indicator]
      rw [this]
      exact ((hdc.comp continuous_snd).measurable.indicator
        (measurableSet_lt measurable_snd measurable_fst)).aestronglyMeasurable
    · simp only [Function.uncurry, indicator]
      have : 0 ≤ d z.2 := by simp only [hd]; positivity
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg this]
      · simpa using this
  have hpt : ∀ᵐ t ∂μ, H a (y - t) = H a y + ∫ u in Ioc 0 y, (Iio t).indicator d u := by
    filter_upwards [h0] with t ht
    rw [setIntegral_indicator measurableSet_Iio]
    rcases le_total t y with hty | hty
    · have : (Ioc 0 y ∩ Iio t : Set ℝ) = Ioo 0 t := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
      rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
        integral_density, H_pos (by linarith), H_pos hy]
      ring
    · have : (Ioc 0 y ∩ Iio t : Set ℝ) =ᵐ[volume] Ioc 0 y := by
        have h1 : (Ioo 0 y : Set ℝ) ⊆ Ioc 0 y ∩ Iio t := fun u hu =>
          ⟨⟨hu.1, hu.2.le⟩, lt_of_lt_of_le hu.2 hty⟩
        refine (LE.le.eventuallyLE inter_subset_left).antisymm ?_
        exact (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := y)).symm.le.trans h1.eventuallyLE
      rw [setIntegral_congr_set this, ← intervalIntegral.integral_of_le hy,
        integral_density, H_neg (by linarith), H_pos hy]
      simp
  have hi2 : Integrable (fun t => ∫ u in Ioc 0 y, (Iio t).indicator d u) μ :=
    hint.integral_prod_left
  rw [integral_congr_ae hpt, integral_add (integrable_const _) hi2]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_integral_swap hint, intervalIntegral.integral_of_le hy]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have : (fun t => (Iio t).indicator d u) =
      fun t => (Ioi u).indicator (fun _ => (1 : ℝ)) t * d u := by
    ext t; simp [indicator]
  simp only [this]
  rw [integral_mul_const, integral_tail]

lemma H_eq {p lam : ℝ} (hp1 : p < 1) {y : ℝ} (hy : 0 ≤ y) :
    H (p * lam) y = p * Real.exp (-(lam * y)) + (1 - p) * (H (p * lam) y +
      ∫ u in (0 : ℝ)..y, Real.exp (-(lam * u)) *
        (p * lam * Real.exp (-(p * lam * (y - u))))) := by
  have hq : 1 - p ≠ 0 := by linarith
  have : ∫ u in (0 : ℝ)..y, Real.exp (-(lam * u)) * (p * lam * Real.exp (-(p * lam * (y - u))))
      = p / (1 - p) * (Real.exp (-(p * lam * y)) - Real.exp (-(lam * y))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => -(p / (1 - p)) * Real.exp (-(lam * u) + -(p * lam * (y - u))))]
    · simp; ring
    · intro u _
      have h1 := ((((hasDerivAt_id u).const_mul lam).neg.add
        (((hasDerivAt_id u).const_sub y).const_mul (p * lam)).neg).exp).const_mul (-(p / (1 - p)))
      refine h1.congr_deriv ?_
      simp only [id, Pi.add_apply, Pi.neg_apply]
      rw [Real.exp_add]
      field_simp
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [this, H_pos hy]
  field_simp
  ring

lemma tail_intervalIntegrable (a b : ℝ) : IntervalIntegrable (fun u => μ.real (Ioi u)) volume a b :=
  (tail_anti (μ := μ)).intervalIntegrable

/-- Lemma 3 of the paper as one inequality. If the tail of `μ` is on one side of `e^(-λx)`, then the
tail of the geometric sum is on the same side of `e^(-pλy)`, and the distance is at least this. -/
lemma Renewal.compare (h : Renewal μ p K) (hμ : μ (Iio 0) = 0) (hp0 : 0 < p) (hp1 : p < 1)
    {lam s : ℝ} (hl : 0 < lam) (hs : s = 1 ∨ s = -1)
    (he : ∀ x, 0 ≤ x → 0 ≤ s * (Real.exp (-(lam * x)) - μ.real (Ioi x))) {y : ℝ} (hy : 0 ≤ y) :
    p * (s * (Real.exp (-(lam * y)) - μ.real (Ioi y))) +
      (1 - p) * (p * lam * Real.exp (-(p * lam * y)) *
        ∫ u in (0 : ℝ)..y, s * (Real.exp (-(lam * u)) - μ.real (Ioi u)))
      ≤ s * (Real.exp (-(p * lam * y)) - K y) := by
  have hq : 0 < 1 - p := by linarith
  have ha : 0 < p * lam := by positivity
  set e : ℝ → ℝ := fun u => s * (Real.exp (-(lam * u)) - μ.real (Ioi u)) with hedef
  have hei : ∀ a b, IntervalIntegrable e volume a b := fun a b =>
    ((Continuous.intervalIntegrable (by fun_prop) a b).sub (tail_intervalIntegrable a b)).const_mul s
  have hHi : ∀ y, Integrable (fun t => H (p * lam) (y - t)) μ := fun y =>
    integrable_shift (H_anti ha.le) (H_nonneg _) (H_le_one ha.le) y
  -- the exact identity
  have key : ∀ y, 0 ≤ y → s * (H (p * lam) y - K y) = p * e y +
      (1 - p) * (∫ u in (0 : ℝ)..y, e u * (p * lam * Real.exp (-(p * lam * (y - u))))) +
      (1 - p) * ∫ t, s * (H (p * lam) (y - t) - K (y - t)) ∂μ := by
    intro y hy
    rw [integral_const_mul, integral_sub (hHi y) (h.integrable y), integral_H hμ ha hy]
    have h1 := H_eq (p := p) (lam := lam) hp1 hy
    have h2 := h.eq y hy
    have h3 : ∫ u in (0 : ℝ)..y, e u * (p * lam * Real.exp (-(p * lam * (y - u)))) =
        s * ((∫ u in (0 : ℝ)..y, Real.exp (-(lam * u)) *
          (p * lam * Real.exp (-(p * lam * (y - u))))) -
        ∫ u in (0 : ℝ)..y, μ.real (Ioi u) * (p * lam * Real.exp (-(p * lam * (y - u))))) := by
      rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul]
      · refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [hedef]; ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact (tail_intervalIntegrable 0 y).mul_continuousOn (by fun_prop)
    rw [h3]
    simp only [hedef]
    linear_combination s * h1 - s * h2
  have hint : ∀ y, 0 ≤ y → Real.exp (-(p * lam * y)) * (p * lam) * (∫ u in (0 : ℝ)..y, e u) ≤
      ∫ u in (0 : ℝ)..y, e u * (p * lam * Real.exp (-(p * lam * (y - u)))) := by
    intro y hy
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hy ((hei 0 y).const_mul _)
      ((hei 0 y).mul_continuousOn (by fun_prop)) fun u hu => ?_
    have h1 : Real.exp (-(p * lam * y)) ≤ Real.exp (-(p * lam * (y - u))) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg ha.le hu.1])
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le (he u hu.1))
    simp only [hedef]; linarith
  have hintpos : ∀ y, 0 ≤ y → 0 ≤ ∫ u in (0 : ℝ)..y, e u := fun y hy =>
    intervalIntegral.integral_nonneg hy fun u hu => he u hu.1
  have hrpos : ∀ y, 0 ≤ y → 0 ≤
      ∫ u in (0 : ℝ)..y, e u * (p * lam * Real.exp (-(p * lam * (y - u)))) := fun y hy =>
    le_trans (by have := hintpos y hy; positivity) (hint y hy)
  have hDi : ∀ y, Integrable (fun t => s * (H (p * lam) (y - t) - K (y - t))) μ := fun y =>
    ((hHi y).sub (h.integrable y)).const_mul s
  have hmax : ∀ x, -(s * (H (p * lam) x - K x)) ≤ 0 := by
    refine max_principle (q := 1 - p) (B := 1) hq.le (by linarith) ?_ ?_
    · intro M hM hD x
      rcases lt_or_ge x 0 with hx | hx
      · rw [H_neg hx.le, h.one x hx]; simp only [sub_self, mul_zero, neg_zero]; positivity
      · have h1 : ∫ _, -M ∂μ ≤ ∫ t, s * (H (p * lam) (x - t) - K (x - t)) ∂μ :=
          integral_mono (integrable_const _) (hDi x) fun t => by
            simp only; linarith [hD (x - t)]
        simp only [integral_const, probReal_univ, one_smul] at h1
        rw [key x hx]
        have h2 := mul_nonneg hp0.le (he x hx)
        have h3 := mul_nonneg hq.le (hrpos x hx)
        have h4 := mul_le_mul_of_nonneg_left h1 hq.le
        simp only [hedef] at h3 ⊢
        linarith
    · intro x
      have := H_nonneg (p * lam) x
      have := H_le_one ha.le x
      have := h.nonneg x
      have := h.le_one x
      rcases hs with rfl | rfl <;> linarith
  have h1 : 0 ≤ ∫ t, s * (H (p * lam) (y - t) - K (y - t)) ∂μ :=
    integral_nonneg fun t => by simpa using hmax (y - t)
  have h2 := key y hy
  rw [H_pos hy] at h2
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left (hint y hy) hq.le
  have h4 := mul_nonneg hq.le h1
  linarith

/-! ## 3. The equation with the minimum -/

lemma tail_eq_cdf (x : ℝ) : μ.real (Ioi x) = 1 - cdf μ x := by
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]

lemma tail_right (x : ℝ) : ContinuousWithinAt (fun x => μ.real (Ioi x)) (Ici x) x := by
  have : (fun x => μ.real (Ioi x)) = fun x => 1 - cdf μ x := funext tail_eq_cdf
  rw [this]
  exact continuousWithinAt_const.sub ((cdf μ).right_continuous x)

lemma pow_sub_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (n : ℕ) :
    a ^ n - b ^ n ≤ n * (a - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ^ n ≤ 1 := pow_le_one₀ hb (hab.trans ha)
    have h2 : 0 ≤ a ^ n - b ^ n := sub_nonneg.2 (pow_le_pow_left₀ hb hab n)
    have : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by ring
    rw [this]; push_cast
    nlinarith

lemma exp_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ b - a := by
  have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (-(b - a))
  have h3 : Real.exp (-a) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h4 := Real.exp_pos (-a)
  rw [h1]
  nlinarith

/-- Every `x` in `(0, M]` is `r^m y` with `y` in `(r M, M]`. -/
lemma descent {r M x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hM : 0 < M) (hx : x ∈ Ioc 0 M) :
    ∃ m : ℕ, ∃ y ∈ Ioc (r * M) M, x = r ^ m * y := by
  obtain ⟨m, h1, h2⟩ := exists_nat_pow_near_of_lt_one (div_pos hx.1 hM)
    ((div_le_one hM).2 hx.2) hr0 hr1
  have hm : 0 < r ^ m := by positivity
  refine ⟨m, x / r ^ m, ⟨?_, ?_⟩, by field_simp⟩
  · rw [lt_div_iff₀ hm]; rw [lt_div_iff₀ hM, pow_succ] at h1; linarith
  · rw [div_le_iff₀ hm]; rw [div_le_iff₀ hM] at h2; linarith

lemma scale {r : ℝ} (hr0 : 0 < r) {g : ℝ → ℝ} (h : ∀ y, 0 < y → r * g y ≤ g (r * y)) (m : ℕ)
    {y : ℝ} (hy : 0 < y) : r ^ m * g y ≤ g (r ^ m * y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := h (r ^ m * y) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left ih hr0.le
    rw [pow_succ', mul_assoc, mul_assoc]
    exact h2.trans h1

section Main

variable {n : ℕ}

/-- If the tail of `μ` is on one side of `e^(-λx)` and comes relatively near to it on a bounded
interval `(0, M]`, then `μ` is exponential. -/
lemma Renewal.exp_of_touch (h : Renewal μ p K) (hμ : μ (Iio 0) = 0) (hp0 : 0 < p) (hp1 : p < 1)
    (hn : 1 ≤ n) (hK : ∀ y, 0 ≤ y → K y = μ.real (Ioi (p / n * y)) ^ n)
    {lam s : ℝ} (hl : 0 < lam) (hs : s = 1 ∨ s = -1)
    (he : ∀ x, 0 ≤ x → 0 ≤ s * (Real.exp (-(lam * x)) - μ.real (Ioi x))) {M : ℝ} (hM : 0 < M)
    (ht : ∀ ε > 0, ∃ x ∈ Ioc 0 M, s * (Real.exp (-(lam * x)) - μ.real (Ioi x)) ≤ ε * x) :
    ∀ x, 0 ≤ x → μ.real (Ioi x) = Real.exp (-(lam * x)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < 1 - p := by linarith
  set r := p / n with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hn0]; linarith
  have hrn : r * n = p := by rw [hr]; field_simp
  set e : ℝ → ℝ := fun u => s * (Real.exp (-(lam * u)) - μ.real (Ioi u)) with hedef
  have hei : ∀ a b, IntervalIntegrable e volume a b := fun a b =>
    ((Continuous.intervalIntegrable (by fun_prop) a b).sub (tail_intervalIntegrable a b)).const_mul s
  have hI : ∀ y, 0 ≤ y → 0 ≤ ∫ u in (0 : ℝ)..y, e u := fun y hy =>
    intervalIntegral.integral_nonneg hy fun u hu => he u hu.1
  -- the main inequality
  have key : ∀ y, 0 ≤ y → p * e y + (1 - p) * (p * lam * Real.exp (-(p * lam * y)) *
      ∫ u in (0 : ℝ)..y, e u) ≤ n * e (r * y) := by
    intro y hy
    refine (h.compare hμ hp0 hp1 hl hs he hy).trans ?_
    have h1 : Real.exp (-(p * lam * y)) = Real.exp (-(lam * (r * y))) ^ n := by
      rw [← Real.exp_nat_mul, ← hrn]; congr 1; ring
    rw [hK y hy, h1]
    have h2 := he (r * y) (by positivity)
    have h3 : Real.exp (-(lam * (r * y))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ lam * (r * y) := by positivity
      linarith
    have h4 := (Real.exp_pos (-(lam * (r * y)))).le
    have h5 : μ.real (Ioi (r * y)) ≤ 1 := measureReal_le_one
    have h6 : 0 ≤ μ.real (Ioi (r * y)) := measureReal_nonneg
    rcases hs with rfl | rfl
    · have := pow_sub_le h6 (by linarith) h3 n
      simp only [hedef]; linarith
    · have := pow_sub_le h4 (by linarith) h5 n
      simp only [hedef]; linarith
  have hscale : ∀ y, 0 < y → r * e y ≤ e (r * y) := by
    intro y hy
    have h1 := key y hy.le
    have h2 := hI y hy.le
    have h3 : 0 ≤ (1 - p) * (p * lam * Real.exp (-(p * lam * y)) * ∫ u in (0 : ℝ)..y, e u) := by
      positivity
    have h4 : r * e y = p * e y / n := by rw [hr]; ring
    rw [h4, div_le_iff₀ hn0]; linarith
  -- the integral of the distance is 0 on every interval
  have hzero : ∀ N, M ≤ N → ∫ u in (0 : ℝ)..N, e u = 0 := by
    intro N hMN
    have hN : 0 < N := hM.trans_le hMN
    refine le_antisymm ?_ (hI N hN.le)
    set c := (1 - p) * (p * lam * Real.exp (-(p * lam * (N / r)))) with hc
    have hc0 : 0 < c := by positivity
    have hb : ∀ ε > 0, c * ∫ u in (0 : ℝ)..N, e u ≤ 0 + ε := by
      intro ε hε
      obtain ⟨x, hx, hxe⟩ := ht (ε / (n * N)) (by positivity)
      obtain ⟨m, y, hy, rfl⟩ := descent hr0 hr1 hN ⟨hx.1, hx.2.trans hMN⟩
      have hy0 : 0 < y := lt_trans (by positivity) hy.1
      have hm : 0 < r ^ m := by positivity
      have h1 := (scale hr0 hscale m hy0).trans hxe
      have h2 : e y ≤ ε / (n * N) * y := by
        rw [show ε / (n * N) * (r ^ m * y) = r ^ m * (ε / (n * N) * y) by ring] at h1
        exact le_of_mul_le_mul_left h1 hm
      have h3 : n * e y ≤ ε := by
        calc n * e y ≤ n * (ε / (n * N) * y) := by gcongr
          _ ≤ n * (ε / (n * N) * N) := by gcongr; exact hy.2
          _ = ε := by field_simp
      have h4 := key (y / r) (by positivity)
      rw [show r * (y / r) = y by field_simp] at h4
      have hNy : N ≤ y / r := by rw [le_div_iff₀ hr0]; linarith [hy.1]
      have h5 : ∫ u in (0 : ℝ)..N, e u ≤ ∫ u in (0 : ℝ)..(y / r), e u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hei 0 N) (hei N (y / r))]
        have : 0 ≤ ∫ u in N..(y / r), e u :=
          intervalIntegral.integral_nonneg hNy fun u hu => he u (hN.le.trans hu.1)
        linarith
      have h6 : c ≤ (1 - p) * (p * lam * Real.exp (-(p * lam * (y / r)))) := by
        rw [hc]; gcongr; exact hy.2
      have h7 : 0 ≤ p * e (y / r) := mul_nonneg hp0.le (he _ (by positivity))
      have h8 := mul_le_mul h6 h5 (hI N hN.le) (by positivity)
      linarith
    have := le_of_forall_pos_le_add hb
    nlinarith
  -- so the distance is 0 everywhere
  have hfin : ∀ x, 0 ≤ x → e x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < e x := lt_of_le_of_ne (he x hx) (Ne.symm hne)
    have hcont : ContinuousWithinAt e (Ici x) x :=
      ((Continuous.continuousWithinAt (by fun_prop)).sub (tail_right x)).const_smul s
    have h1 : ∀ᶠ u in 𝓝[≥] x, e x / 2 < e u := hcont.eventually (lt_mem_nhds (by linarith))
    obtain ⟨b, hb, hbs⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 h1
    have hxb : x < b := hb
    set N := max M b with hN
    have h2 := hzero N (le_max_left _ _)
    have h3 : ∫ _ in x..b, e x / 2 ≤ ∫ u in x..b, e u :=
      intervalIntegral.integral_mono_on hxb.le (by simp) (hei x b) fun u hu => (hbs hu).le
    have h4 : ∫ u in x..b, e u ≤ ∫ u in (0 : ℝ)..N, e u := by
      refine intervalIntegral.integral_mono_interval hx hxb.le (le_max_right _ _) ?_ (hei 0 N)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact he u hu.1.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    have : 0 < (b - x) * (e x / 2) := mul_pos (by linarith) (by linarith)
    linarith
  intro x hx
  have := hfin x hx
  rcases hs with rfl | rfl <;> simp only [hedef] at this <;> linarith

variable (h : Renewal μ p K) (hμ : μ (Iio 0) = 0) (hμ0 : μ {0} < 1) (hp0 : 0 < p) (hp1 : p < 1)
  (hn : 1 ≤ n) (hK : ∀ y, 0 ≤ y → K y = μ.real (Ioi (p / n * y)) ^ n)

include hμ hμ0 in
lemma exists_tail_pos : ∃ x, 0 < x ∧ 0 < μ.real (Ioi x) := by
  by_contra hcon
  push Not at hcon
  have h1 : μ.real (Ioi 0) ≤ 0 := by
    have h2 : Tendsto (fun x => μ.real (Ioi x)) (𝓝[>] 0) (𝓝 (μ.real (Ioi 0))) :=
      (tail_right 0).mono Ioi_subset_Ici_self
    exact le_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with x hx using hcon x hx)
  have h2 : μ (Ioi 0) = 0 := by
    have := le_antisymm h1 measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at this
  have h3 : μ {0}ᶜ = 0 := by
    have : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by ext x; simp
    rw [this]; exact measure_union_null hμ h2
  rw [prob_compl_eq_zero_iff (measurableSet_singleton 0)] at h3
  exact hμ0.ne h3

include h hμ hμ0 hp0 hp1 hn hK

/-- `X` is unbounded. -/
lemma Renewal.tail_pos (x : ℝ) : 0 < μ.real (Ioi x) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨z, hz, hTz⟩ := exists_tail_pos hμ hμ0
  have h1 : 0 < K z := by
    have : 0 ≤ ∫ t, K (z - t) ∂μ := integral_nonneg fun t => h.nonneg _
    rw [h.eq z hz.le]
    have := mul_nonneg (by linarith : 0 ≤ 1 - p) this
    positivity
  have h2 : ∀ m : ℕ, 0 < K (m * z) := by
    intro m
    induction m with
    | zero =>
      have : K z ≤ K 0 := h.anti hz.le
      simpa using h1.trans_le this
    | succ m ih =>
      have := h.supermul hp0 hp1 hz.le (m * z)
      push_cast
      rw [show ((m : ℝ) + 1) * z = m * z + z by ring]
      have h3 : 0 < (1 - p) * K (m * z) * K z := by
        have : 0 < 1 - p := by linarith
        positivity
      linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (max x 0 / (p / n) / z)
  have h3 := h2 m
  have h4 : 0 ≤ (m : ℝ) * z := by positivity
  rw [hK _ h4] at h3
  have h5 : 0 < μ.real (Ioi (p / n * (m * z))) := by
    refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
    rw [← h0, zero_pow (by omega)] at h3
    exact lt_irrefl _ h3
  refine h5.trans_le (tail_anti ?_)
  rw [div_le_iff₀ hz, div_le_iff₀ (by positivity)] at hm
  linarith [le_max_left x 0]

/-- `-log P(X > x)` is at least a multiple of `x` near 0. -/
lemma Renewal.psi_lower (M : ℝ) (hM : 0 < M) :
    ∃ c > 0, ∀ x ∈ Ioc 0 M, c * x ≤ -Real.log (μ.real (Ioi x)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT := h.tail_pos hμ hμ0 hp0 hp1 hn hK
  set r := p / n with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hn0]; linarith
  set F : ℝ → ℝ := fun x => 1 - μ.real (Ioi x) with hF
  have hscale : ∀ y, 0 < y → r * F y ≤ F (r * y) := by
    intro y hy
    have h1 := h.upper hp1 hy.le
    rw [hK y hy.le] at h1
    have h2 := pow_sub_le (measureReal_nonneg (μ := μ) (s := Ioi (r * y))) measureReal_le_one
      le_rfl n
    have h4 : r * F y = p * F y / n := by rw [hr]; ring
    rw [h4, div_le_iff₀ hn0]; simp only [hF]; rw [one_pow] at h2; linarith
  obtain ⟨z, hz, hFz⟩ : ∃ z, 0 < z ∧ 0 < F z := by
    have h1 : Tendsto (fun x => cdf μ x) atTop (𝓝 1) := tendsto_cdf_atTop μ
    obtain ⟨z, h2, h3⟩ := ((h1.eventually (lt_mem_nhds (zero_lt_one))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨z, h3, ?_⟩
    simp only [hF, tail_eq_cdf]; linarith
  set N := max M (z / r) with hN
  have hN0 : 0 < N := hM.trans_le (le_max_left _ _)
  have hzN : z ≤ r * N := by
    have : z / r ≤ N := le_max_right _ _
    rw [div_le_iff₀ hr0] at this; linarith
  refine ⟨F z / N, by positivity, fun x hx => ?_⟩
  obtain ⟨m, y, hy, rfl⟩ := descent hr0 hr1 hN0 ⟨hx.1, hx.2.trans (le_max_left _ _)⟩
  have hy0 : 0 < y := lt_trans (by positivity) hy.1
  have h1 := scale hr0 hscale m hy0
  have h2 : F z ≤ F y := by
    have : μ.real (Ioi y) ≤ μ.real (Ioi z) := tail_anti (hzN.trans hy.1.le)
    simp only [hF]; linarith
  have h3 : F (r ^ m * y) ≤ -Real.log (μ.real (Ioi (r ^ m * y))) := by
    have := Real.log_le_sub_one_of_pos (hT (r ^ m * y))
    simp only [hF]; linarith
  refine le_trans ?_ (h1.trans h3)
  calc F z / N * (r ^ m * y) = r ^ m * (F z * (y / N)) := by ring
    _ ≤ r ^ m * (F y * 1) := by
        gcongr
        · exact hFz.le.trans h2
        · exact (div_le_one hN0).2 hy.2
    _ = r ^ m * F y := by ring

/-- `-log P(X > x)` is at most a multiple of `x` near 0. -/
lemma Renewal.psi_upper (M : ℝ) (hM : 0 < M) :
    ∃ C, ∀ x ∈ Ioc 0 M, -Real.log (μ.real (Ioi x)) ≤ C * x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT := h.tail_pos hμ hμ0 hp0 hp1 hn hK
  set r := p / n with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hn0]; linarith
  set w : ℝ → ℝ := fun x => (μ.real (Ioi x))⁻¹ - 1 with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    have := (one_le_inv₀ (hT x)).2 measureReal_le_one
    simp only [hw]; linarith
  have hscale : ∀ y, 0 < y → w (r * y) ≤ r * w y := by
    intro y hy
    have h1 := h.lower hμ hp1 hy.le
    rw [hK y hy.le] at h1
    have h2 := one_add_mul_le_pow (a := w (r * y)) (by linarith [hw0 (r * y)]) n
    have h3 : (1 + w (r * y)) ^ n = (μ.real (Ioi (r * y)) ^ n)⁻¹ := by simp [hw]
    have h4 : (μ.real (Ioi (r * y)) ^ n)⁻¹ ≤ 1 + p * w y := by
      have a := hT (r * y)
      have b := hT y
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have : 1 + p * w y = (p + (1 - p) * μ.real (Ioi y)) / μ.real (Ioi y) := by
        simp only [hw]; field_simp; ring
      rw [this, div_mul_eq_mul_div, le_div_iff₀ b]
      linarith
    have h5 : r * w y = p * w y / n := by rw [hr]; ring
    rw [h5, le_div_iff₀ hn0]; linarith
  have hneg : ∀ y, 0 < y → r * (-w y) ≤ -w (r * y) := fun y hy => by linarith [hscale y hy]
  refine ⟨w M / (r * M), fun x hx => ?_⟩
  obtain ⟨m, y, hy, rfl⟩ := descent hr0 hr1 hM hx
  have hy0 : 0 < y := lt_trans (by positivity) hy.1
  have h1 := scale (g := fun y => -w y) hr0 hneg m hy0
  have h2 : w y ≤ w M := by
    have : μ.real (Ioi M) ≤ μ.real (Ioi y) := tail_anti hy.2
    have := inv_anti₀ (hT M) this
    simp only [hw]; linarith
  have h3 : -Real.log (μ.real (Ioi (r ^ m * y))) ≤ w (r ^ m * y) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 (hT (r ^ m * y)))
    rwa [Real.log_inv] at this
  calc _ ≤ w (r ^ m * y) := h3
    _ ≤ r ^ m * (w y * 1) := by linarith
    _ ≤ r ^ m * (w M * (y / (r * M))) := by
        gcongr
        · exact hw0 M
        · exact (one_le_div (by positivity)).2 hy.1.le
    _ = w M / (r * M) * (r ^ m * y) := by ring

/-- Lemma 2 of the paper: `-log P(X > x) / x` has a limit at infinity. -/
lemma Renewal.psi_limit :
    ∃ l, Tendsto (fun x => -Real.log (μ.real (Ioi x)) / x) atTop (𝓝 l) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < 1 - p := by linarith
  have hT := h.tail_pos hμ hμ0 hp0 hp1 hn hK
  set r := p / n with hr
  have hr0 : 0 < r := by positivity
  set ψ : ℝ → ℝ := fun x => -Real.log (μ.real (Ioi x)) with hψ
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => by
    have := Real.log_nonpos (hT x).le measureReal_le_one
    simp only [hψ]; linarith
  have hmono : Monotone ψ := fun x y hxy =>
    neg_le_neg (Real.log_le_log (hT y) (tail_anti hxy))
  set C := -Real.log (1 - p) / n with hC
  have hC0 : 0 ≤ C := by
    have := Real.log_nonpos hq.le (by linarith)
    exact div_nonneg (by linarith) hn0.le
  have hsub : ∀ x y, 0 ≤ x → 0 ≤ y → ψ (x + y) ≤ ψ x + ψ y + C := by
    intro x y hx hy
    have h1 := h.supermul hp0 hp1 (y := y / r) (by positivity) (x / r)
    rw [hK _ (by positivity), hK _ (by positivity), hK _ (by positivity),
      show r * (x / r) = x by field_simp, show r * (y / r) = y by field_simp,
      show r * (x / r + y / r) = x + y by field_simp] at h1
    have a := hT x
    have b := hT y
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at h2
    have h3 : ψ x + ψ y + C - ψ (x + y) = (n * Real.log (μ.real (Ioi (x + y))) -
        (Real.log (1 - p) + n * Real.log (μ.real (Ioi x)) + n * Real.log (μ.real (Ioi y)))) / n := by
      simp only [hψ, hC]; field_simp; ring
    have h4 := div_nonneg (sub_nonneg.2 h2) hn0.le
    rw [← h3] at h4
    linarith
  have hS : Subadditive fun k : ℕ => ψ k + C := by
    intro a b
    have := hsub a b (by positivity) (by positivity)
    push_cast; linarith
  have hlim := hS.tendsto_lim ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact div_nonneg (add_nonneg (hψ0 _) hC0) (by positivity)⟩
  set l := hS.lim
  have hlim2 : Tendsto (fun k : ℕ => ψ k / k) atTop (𝓝 l) := by
    have h1 : Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
    have h2 := hlim.sub h1
    rw [sub_zero] at h2
    refine h2.congr fun k => ?_
    rw [← sub_div]; simp
  refine ⟨l, ?_⟩
  have hf : Tendsto (fun x : ℝ => ψ ⌊x⌋₊ / ⌊x⌋₊ * ((⌊x⌋₊ : ℝ) / x)) atTop (𝓝 (l * 1)) :=
    (hlim2.comp (tendsto_nat_floor_atTop (α := ℝ))).mul tendsto_nat_floor_div_atTop
  have hc : Tendsto (fun x : ℝ => ψ ⌈x⌉₊ / ⌈x⌉₊ * ((⌈x⌉₊ : ℝ) / x)) atTop (𝓝 (l * 1)) :=
    (hlim2.comp (tendsto_nat_ceil_atTop (α := ℝ))).mul tendsto_nat_ceil_div_atTop
  rw [mul_one] at hf hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hc ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h1 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.2 hx
    rw [div_mul_div_cancel₀ h1.ne']
    exact div_le_div_of_nonneg_right (hmono (Nat.floor_le (by linarith))) (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h1 : (0 : ℝ) < ⌈x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
    rw [div_mul_div_cancel₀ h1.ne']
    exact div_le_div_of_nonneg_right (hmono (Nat.le_ceil x)) (by linarith)

/-- The theorem for the tail functions. -/
theorem Renewal.exponential :
    ∃ lam > 0, ∀ x, 0 ≤ x → μ.real (Ioi x) = Real.exp (-(lam * x)) := by
  have hT := h.tail_pos hμ hμ0 hp0 hp1 hn hK
  obtain ⟨l, hl⟩ := h.psi_limit hμ hμ0 hp0 hp1 hn hK
  have hlow := h.psi_lower hμ hμ0 hp0 hp1 hn hK
  have hupp := h.psi_upper hμ hμ0 hp0 hp1 hn hK
  set ψ : ℝ → ℝ := fun x => -Real.log (μ.real (Ioi x)) with hψ
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => by
    have := Real.log_nonpos (hT x).le measureReal_le_one
    simp only [hψ]; linarith
  have hexp : ∀ x, μ.real (Ioi x) = Real.exp (-ψ x) := fun x => by
    simp only [hψ, neg_neg]; rw [Real.exp_log (hT x)]
  set S := (fun x => ψ x / x) '' Ioi 0 with hSdef
  have hSne : S.Nonempty := ⟨_, 1, by simp, rfl⟩
  have hT0 : μ.real (Ioi 0) ≤ 1 := measureReal_le_one
  by_cases hA : ∃ x > 0, ψ x / x < l
  · -- the infimum is approached on a bounded interval
    obtain ⟨x₀, hx₀, hx₀l⟩ := hA
    have hbdd : BddBelow S := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact div_nonneg (hψ0 x) (le_of_lt hx)⟩
    set a := sInf S with ha
    have hal : a < l := (csInf_le hbdd ⟨x₀, hx₀, rfl⟩).trans_lt hx₀l
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds (by linarith : (a + l) / 2 < l)))
    set M := max M₀ 1
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨c, hc, hcx⟩ := hlow M hM
    have hle : ∀ x, 0 < x → a * x ≤ ψ x := fun x hx =>
      (le_div_iff₀ hx).1 (csInf_le hbdd ⟨x, hx, rfl⟩)
    have hapos : 0 < a := by
      have h1 : min c ((a + l) / 2) ≤ a := by
        refine le_csInf hSne ?_
        rintro _ ⟨x, hx, rfl⟩
        rcases le_total x M with hxM | hxM
        · exact (min_le_left _ _).trans ((le_div_iff₀ hx).2 (hcx x ⟨hx, hxM⟩))
        · exact (min_le_right _ _).trans (hM₀ x ((le_max_left _ _).trans hxM)).le
      rcases min_le_iff.1 h1 with h2 | h2 <;> linarith
    refine ⟨a, hapos, h.exp_of_touch hμ hp0 hp1 hn hK (s := 1) hapos (Or.inl rfl) ?_ hM ?_⟩
    · intro x hx
      rcases hx.eq_or_lt with rfl | hx
      · simp
      · rw [hexp x, one_mul, sub_nonneg]
        exact Real.exp_le_exp.2 (neg_le_neg (hle x hx))
    · intro ε hε
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne
        (show sInf S < a + min ε ((l - a) / 2) by
          have : 0 < min ε ((l - a) / 2) := lt_min hε (by linarith)
          linarith)
      have hx0 : 0 < x := hx
      simp only at hlt
      have hxM : x ≤ M := by
        by_contra hcon
        have h1 := hM₀ x ((le_max_left _ _).trans (not_le.1 hcon).le)
        have := min_le_right ε ((l - a) / 2)
        linarith
      refine ⟨x, ⟨hx0, hxM⟩, ?_⟩
      have h1 : ψ x ≤ (a + ε) * x := by
        rw [← div_le_iff₀ hx0]; linarith [min_le_left ε ((l - a) / 2)]
      rw [hexp x, one_mul]
      have := exp_sub_le (by positivity) (hle x hx0)
      linarith
  by_cases hB : ∃ x > 0, l < ψ x / x
  · -- the supremum is approached on a bounded interval
    obtain ⟨x₀, hx₀, hx₀l⟩ := hB
    have hbdd : BddAbove S := by
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (by linarith : l < l + 1)))
      obtain ⟨C, hC⟩ := hupp (max M₀ 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
      refine ⟨max C (l + 1), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rcases le_total x (max M₀ 1) with hxM | hxM
      · exact ((div_le_iff₀ hx).2 (hC x ⟨hx, hxM⟩)).trans (le_max_left _ _)
      · exact (hM₀ x ((le_max_left _ _).trans hxM)).le.trans (le_max_right _ _)
    set a := sSup S with ha
    have hal : l < a := hx₀l.trans_le (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
    have hl0 : 0 ≤ l := ge_of_tendsto hl (by
      filter_upwards [eventually_gt_atTop 0] with x hx using div_nonneg (hψ0 x) hx.le)
    have hapos : 0 < a := by linarith
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (by linarith : l < (a + l) / 2)))
    set M := max M₀ 1
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hle : ∀ x, 0 < x → ψ x ≤ a * x := fun x hx =>
      (div_le_iff₀ hx).1 (le_csSup hbdd ⟨x, hx, rfl⟩)
    have hzero : ψ 0 = 0 := by
      have h1 : Tendsto (fun x => μ.real (Ioi x)) (𝓝[>] 0) (𝓝 (μ.real (Ioi 0))) :=
        (tail_right 0).mono Ioi_subset_Ici_self
      have h2 : Tendsto (fun x => Real.exp (-(a * x))) (𝓝[>] 0) (𝓝 (Real.exp (-(a * 0)))) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      have h3 : Real.exp (-(a * 0)) ≤ μ.real (Ioi 0) := by
        refine le_of_tendsto_of_tendsto h2 h1 ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [hexp x]; exact Real.exp_le_exp.2 (neg_le_neg (hle x hx))
      have h4 : μ.real (Ioi 0) = 1 := le_antisymm hT0 (by simpa using h3)
      simp [hψ, h4]
    refine ⟨a, hapos, h.exp_of_touch hμ hp0 hp1 hn hK (s := -1) hapos (Or.inr rfl) ?_ hM ?_⟩
    · intro x hx
      rcases hx.eq_or_lt with rfl | hx
      · rw [hexp 0, hzero]; simp
      · have := Real.exp_le_exp.2 (neg_le_neg (hle x hx))
        rw [hexp x]; linarith
    · intro ε hε
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hSne
        (show a - min ε ((a - l) / 2) < sSup S by
          have : 0 < min ε ((a - l) / 2) := lt_min hε (by linarith)
          linarith)
      have hx0 : 0 < x := hx
      simp only at hlt
      have hxM : x ≤ M := by
        by_contra hcon
        have h1 := hM₀ x ((le_max_left _ _).trans (not_le.1 hcon).le)
        have := min_le_right ε ((a - l) / 2)
        linarith
      refine ⟨x, ⟨hx0, hxM⟩, ?_⟩
      have h1 : (a - ε) * x ≤ ψ x := by
        rw [← le_div_iff₀ hx0]; linarith [min_le_left ε ((a - l) / 2)]
      rw [hexp x]
      have := exp_sub_le (hψ0 x) (hle x hx0)
      linarith
  · -- the quotient is constant
    push Not at hA hB
    have heq : ∀ x, 0 < x → ψ x = l * x := fun x hx =>
      (div_eq_iff hx.ne').1 (le_antisymm (hB x hx) (hA x hx))
    obtain ⟨c, hc, hcx⟩ := hlow 1 one_pos
    have hl0 : 0 < l := by
      have := hcx 1 ⟨one_pos, le_rfl⟩
      have h2 := heq 1 one_pos
      simp only [hψ] at h2
      linarith
    refine ⟨l, hl0, fun x hx => ?_⟩
    rcases hx.eq_or_lt with rfl | hx
    · have h1 : Tendsto (fun x => μ.real (Ioi x)) (𝓝[>] 0) (𝓝 (μ.real (Ioi 0))) :=
        (tail_right 0).mono Ioi_subset_Ici_self
      have h2 : Tendsto (fun x => Real.exp (-(l * x))) (𝓝[>] 0) (𝓝 (Real.exp (-(l * 0)))) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hexp x, heq x hx]
    · rw [hexp x, heq x hx]

end Main

/-! ## 4. The law of the geometric sum -/

open scoped ENNReal
open Measure

/-- The law of `X₁ + … + X_k` for independent `X_i` with the law `μ`. -/
def convPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => dirac 0
  | k + 1 => convPow μ k ∗ μ

/-- The law of `X₁ + … + X_ν`, where `P(ν = k) = p (1 - p)^(k-1)` for `k = 1, 2, …`. -/
def geomSum (p : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (p * (1 - p) ^ k) • convPow μ (k + 1)

instance convPow_prob (k : ℕ) : IsProbabilityMeasure (convPow μ k) := by
  induction k with
  | zero => exact dirac.isProbabilityMeasure
  | succ k ih => exact probabilitymeasure_of_probabilitymeasures_conv _ _

lemma convPow_one : convPow μ 1 = μ := by
  simp [convPow, dirac_zero_conv]

lemma tsum_weights (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' k : ℕ, ENNReal.ofReal (p * (1 - p) ^ k) = 1 := by
  have h1 := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p) (by linarith)).mul_left p
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hp0.le (pow_nonneg (by linarith) k))
    h1.summable, h1.tsum_eq]
  rw [show p * (1 - (1 - p))⁻¹ = 1 by rw [sub_sub_cancel]; exact mul_inv_cancel₀ hp0.ne']
  simp

omit [IsProbabilityMeasure μ] in
lemma geomSum_apply {A : Set ℝ} (hA : MeasurableSet A) :
    geomSum p μ A = ∑' k : ℕ, ENNReal.ofReal (p * (1 - p) ^ k) * convPow μ (k + 1) A := by
  simp [geomSum, Measure.sum_apply _ hA]

lemma geomSum_prob (hp0 : 0 < p) (hp1 : p < 1) : IsProbabilityMeasure (geomSum p μ) :=
  ⟨by rw [geomSum_apply MeasurableSet.univ]; simp [tsum_weights hp0 hp1]⟩

lemma convPow_succ_apply (k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    convPow μ (k + 1) A = ∫⁻ t, convPow μ k ((fun x => t + x) ⁻¹' A) ∂μ := by
  rw [convPow, conv_comm, Measure.conv, Measure.map_apply (by fun_prop) hA,
    Measure.prod_apply (measurable_add hA)]
  rfl

lemma convPow_neg (hμ : μ (Iio 0) = 0) (k : ℕ) : convPow μ k (Iio 0) = 0 := by
  have h0 : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]; simpa [Iio_def] using hμ
  induction k with
  | zero => simp [convPow]
  | succ k ih =>
    rw [convPow_succ_apply k measurableSet_Iio, lintegral_eq_zero_iff' ]
    · filter_upwards [h0] with t ht
      refine measure_mono_null (fun x hx => ?_) ih
      simp only [mem_preimage, mem_Iio] at hx ⊢
      linarith
    · have : Antitone fun t => convPow μ k ((fun x => t + x) ⁻¹' Iio 0) := fun a b hab =>
        measure_mono fun x hx => by
          simp only [mem_preimage, mem_Iio] at hx ⊢
          linarith
      exact this.measurable.aemeasurable

lemma geomSum_neg (hμ : μ (Iio 0) = 0) : geomSum p μ (Iio 0) = 0 := by
  rw [geomSum_apply measurableSet_Iio]
  simp [convPow_neg hμ]

/-- Either `ν = 1`, or one term is followed by a new geometric sum. -/
lemma geomSum_tail (hp1 : p < 1) (y : ℝ) :
    geomSum p μ (Ioi y) = ENNReal.ofReal p * μ (Ioi y) +
      ENNReal.ofReal (1 - p) * ∫⁻ t, geomSum p μ (Ioi (y - t)) ∂μ := by
  have hpre : ∀ t : ℝ, (fun x => t + x) ⁻¹' Ioi y = Ioi (y - t) := fun t => by
    ext x; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  have hmeas : ∀ k, Measurable fun t => convPow μ k (Ioi (y - t)) := fun k => by
    have : Monotone fun t => convPow μ k (Ioi (y - t)) := fun a b hab =>
      measure_mono (Ioi_subset_Ioi (by linarith))
    exact this.measurable
  rw [geomSum_apply measurableSet_Ioi, tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · simp [convPow_one]
  · simp_rw [geomSum_apply measurableSet_Ioi]
    rw [lintegral_tsum fun k => ((hmeas _).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [lintegral_const_mul _ (hmeas _), convPow_succ_apply (k + 1) measurableSet_Ioi,
      ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
    simp_rw [hpre]
    congr 2
    ring

lemma geomSum_renewal (hμ : μ (Iio 0) = 0) (hp0 : 0 < p) (hp1 : p < 1) :
    Renewal μ p fun y => (geomSum p μ).real (Ioi y) := by
  have := geomSum_prob (μ := μ) hp0 hp1
  have hanti : Antitone fun y => (geomSum p μ).real (Ioi y) := tail_anti
  refine ⟨hanti, fun y hy => ?_, fun y => measureReal_nonneg, fun y _ => ?_⟩
  · have h1 : geomSum p μ (Ioi y)ᶜ = 0 :=
      measure_mono_null (fun x hx => by
        simp only [compl_Ioi, mem_Iic, mem_Iio] at hx ⊢; linarith) (geomSum_neg (p := p) hμ)
    have := (prob_compl_eq_zero_iff measurableSet_Ioi).1 h1
    simp [Measure.real, this]
  · have hmeas : Measurable fun t => geomSum p μ (Ioi (y - t)) := by
      have : Monotone fun t => geomSum p μ (Ioi (y - t)) := fun a b hab =>
        measure_mono (Ioi_subset_Ioi (by linarith))
      exact this.measurable
    have hfin : ∫⁻ t, geomSum p μ (Ioi (y - t)) ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun t => prob_le_one
        _ = 1 := by simp
    simp only [Measure.real]
    rw [integral_toReal hmeas.aemeasurable (Eventually.of_forall fun t => measure_lt_top _ _),
      geomSum_tail hp1, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by linarith)]

/-! ## 5. The theorem for laws -/

lemma eq_expMeasure {lam : ℝ} (hl : 0 < lam) (hμ : μ (Iio 0) = 0)
    (h : ∀ x, 0 ≤ x → μ.real (Ioi x) = Real.exp (-(lam * x))) : μ = expMeasure lam := by
  have := isProbabilityMeasure_expMeasure hl
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [cdf_expMeasure_eq hl]
  split_ifs with hx
  · rw [← h x hx, tail_eq_cdf]; ring
  · rw [cdf_eq_real, measureReal_eq_zero_iff]
    exact measure_mono_null (fun z hz => by
      simp only [mem_Iic, mem_Iio] at hz ⊢; linarith) hμ

lemma expMeasure_tail {lam : ℝ} (hl : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure lam).real (Ioi x) = Real.exp (-(lam * x)) := by
  have := isProbabilityMeasure_expMeasure hl
  rw [tail_eq_cdf, cdf_expMeasure_eq hl, if_pos hx]; ring

lemma expMeasure_neg {lam : ℝ} (hl : 0 < lam) : expMeasure lam (Iio 0) = 0 := by
  have := isProbabilityMeasure_expMeasure hl
  have h1 := expMeasure_tail hl le_rfl
  have h2 : (expMeasure lam).real (Iic 0) = 0 := by
    rw [tail_eq_cdf, cdf_eq_real] at h1
    simp at h1; simpa using h1
  rw [measureReal_eq_zero_iff] at h2
  exact measure_mono_null Iio_subset_Iic_self h2

/-- **Theorem 1 for laws.** `μ` is a law on `[0, ∞)`, not concentrated in 0. If
`P(p S_ν > p y) = P(n min(X₁, …, X_n) > p y)` for all `y ≥ 0`, then `μ` is exponential. -/
theorem exponential_of_geomSum (hμ : μ (Iio 0) = 0) (hμ0 : μ {0} < 1) (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ y, 0 ≤ y → geomSum p μ (Ioi y) = μ (Ioi (p / n * y)) ^ n) :
    ∃ lam > 0, μ = expMeasure lam := by
  obtain ⟨lam, hl, hlam⟩ := (geomSum_renewal hμ hp0 hp1).exponential (n := n) hμ hμ0 hp0 hp1 hn
    fun y hy => by simp [Measure.real, h y hy]
  exact ⟨lam, hl, eq_expMeasure hl hμ hlam⟩

/-- **The converse for laws.** Every exponential law satisfies the equation. -/
theorem geomSum_expMeasure (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hl : 0 < lam) (y : ℝ) (hy : 0 ≤ y) :
    geomSum p (expMeasure lam) (Ioi y) = expMeasure lam (Ioi (p / n * y)) ^ n := by
  have := isProbabilityMeasure_expMeasure hl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := geomSum_prob (μ := expMeasure lam) hp0 hp1
  have h1 := geomSum_renewal (expMeasure_neg hl) hp0 hp1
  have he : ∀ s x, 0 ≤ x →
      s * (Real.exp (-(lam * x)) - (expMeasure lam).real (Ioi x)) = 0 := fun s x hx => by
    rw [expMeasure_tail hl hx]; ring
  have hI : ∀ s, ∫ u in (0 : ℝ)..y,
      s * (Real.exp (-(lam * u)) - (expMeasure lam).real (Ioi u)) = 0 := fun s => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp
    · rw [uIcc_of_le hy] at hu
      exact he s u hu.1
  have h2 := h1.compare (expMeasure_neg hl) hp0 hp1 (s := 1) hl (Or.inl rfl)
    (fun x hx => (he 1 x hx).ge) hy
  have h3 := h1.compare (expMeasure_neg hl) hp0 hp1 (s := -1) hl (Or.inr rfl)
    (fun x hx => (he (-1) x hx).ge) hy
  rw [he _ y hy, hI] at h2 h3
  simp only [mul_zero, add_zero] at h2 h3
  have h4 : (geomSum p (expMeasure lam)).real (Ioi y) = Real.exp (-(p * lam * y)) := by linarith
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_pow]
  change (geomSum p (expMeasure lam)).real (Ioi y) = (expMeasure lam).real (Ioi (p / n * y)) ^ n
  rw [h4, expMeasure_tail hl (by positivity), ← Real.exp_nat_mul]
  congr 1
  field_simp

/-! ## 6. The theorem for random variables -/

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {ν : Ω → ℕ}

lemma law_sum (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (k : ℕ) :
    P.map (fun ω => ∑ i ∈ Finset.range k, X i ω) = convPow (P.map (X 0)) k := by
  induction k with
  | zero => simp [convPow]
  | succ k ih =>
    have h2 : (∑ j ∈ Finset.range k, X j) = fun ω => ∑ i ∈ Finset.range k, X i ω := by
      ext ω; simp
    have h1 := (hind.indepFun_sum_range_succ hX k).map_add_eq_map_conv_map
      (by rw [h2]; exact Finset.measurable_sum _ fun i _ => hX i) (hX k)
    rw [convPow, ← ih, ← (hid k).map_eq, ← h2, ← h1]
    congr 1
    ext ω; simp [Finset.sum_range_succ]

lemma sum_tail (hX : ∀ i, Measurable (X i)) (hν : Measurable ν) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hνX : IndepFun ν (fun ω i => X i ω) P)
    (hp0 : 0 < p) (hp1 : p < 1) (hlaw : ∀ k, P {ω | ν ω = k + 1} = ENNReal.ofReal (p * (1 - p) ^ k))
    (y : ℝ) :
    P {ω | y < ∑ i ∈ Finset.range (ν ω), X i ω} = geomSum p (P.map (X 0)) (Ioi y) := by
  have hm : ∀ k : ℕ, MeasurableSet {ω | ν ω = k + 1} := fun k => hν (measurableSet_singleton (k + 1))
  have hS : ∀ k : ℕ, Measurable fun ω => ∑ i ∈ Finset.range k, X i ω := fun k =>
    Finset.measurable_sum _ fun i _ => hX i
  have hd : Pairwise (Function.onFun Disjoint fun k : ℕ => {ω | ν ω = k + 1}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    simp only [mem_ofPred_eq] at h1 h2
    omega
  have hae : ∀ᵐ ω ∂P, ω ∈ ⋃ k : ℕ, {ω | ν ω = k + 1} := by
    refine (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hm)).2 ?_
    rw [measure_iUnion hd hm]
    simp_rw [hlaw]
    exact tsum_weights hp0 hp1
  have h1 : P {ω | y < ∑ i ∈ Finset.range (ν ω), X i ω} =
      P (⋃ k : ℕ, {ω | ν ω = k + 1} ∩ {ω | y < ∑ i ∈ Finset.range (k + 1), X i ω}) := by
    refine measure_congr ?_
    filter_upwards [hae] with ω hω
    obtain ⟨k, hk⟩ := mem_iUnion.1 hω
    simp only [mem_ofPred_eq] at hk
    refine propext ⟨fun h => mem_iUnion.2 ⟨k, hk, ?_⟩, fun h => ?_⟩
    · have h' : y < ∑ i ∈ Finset.range (ν ω), X i ω := h
      rwa [hk] at h'
    · obtain ⟨j, hj, hj2⟩ := mem_iUnion.1 h
      change y < ∑ i ∈ Finset.range (ν ω), X i ω
      rw [show ν ω = j + 1 from hj]; exact hj2
  have := isProbabilityMeasure_map (μ := P) (hX 0).aemeasurable
  rw [h1, measure_iUnion (fun a b hab => (hd hab).mono inter_subset_left inter_subset_left)
    fun k => (hm k).inter (measurableSet_lt measurable_const (hS _)),
    geomSum_apply measurableSet_Ioi]
  refine tsum_congr fun k => ?_
  have h2 := hνX.measure_inter_preimage_eq_mul {k + 1} {x : ℕ → ℝ | y < ∑ i ∈ Finset.range (k + 1), x i}
    (measurableSet_singleton _) (measurableSet_lt measurable_const (by fun_prop))
  rw [← hlaw k, ← law_sum hX hind hid, Measure.map_apply (hS _) measurableSet_Ioi]
  exact h2

omit [IsProbabilityMeasure P] in
lemma min_tail (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {n : ℕ} (hn : (Finset.range n).Nonempty) (y : ℝ) :
    P {ω | y < (Finset.range n).inf' hn fun i => X i ω} = P.map (X 0) (Ioi y) ^ n := by
  have h1 : {ω | y < (Finset.range n).inf' hn fun i => X i ω} =
      ⋂ i ∈ Finset.range n, X i ⁻¹' Ioi y := by
    ext ω; simp [Finset.lt_inf'_iff]
  rw [h1, hind.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ => Ioi y)
    fun i _ => measurableSet_Ioi]
  have h2 : ∀ i, P (X i ⁻¹' Ioi y) = P.map (X 0) (Ioi y) := fun i => by
    rw [← (hid i).map_eq, Measure.map_apply (hX i) measurableSet_Ioi]
  simp [h2]

/-- `p S_ν` and `n min(X₁, …, X_n)` have the same law exactly if the tails satisfy the equation. -/
lemma identDistrib_iff (hX : ∀ i, Measurable (X i)) (hν : Measurable ν) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hνX : IndepFun ν (fun ω i => X i ω) P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hp0 : 0 < p) (hp1 : p < 1) (hlaw : ∀ k, P {ω | ν ω = k + 1} = ENNReal.ofReal (p * (1 - p) ^ k))
    {n : ℕ} (hn : 0 < n) :
    IdentDistrib (fun ω => p * ∑ i ∈ Finset.range (ν ω), X i ω)
      (fun ω => n * (Finset.range n).inf' (Finset.nonempty_range_iff.2 hn.ne') fun i => X i ω) P P ↔
    ∀ y, 0 ≤ y → geomSum p (P.map (X 0)) (Ioi y) = P.map (X 0) (Ioi (p / n * y)) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hprob : IsProbabilityMeasure (P.map (X 0)) := isProbabilityMeasure_map (hX 0).aemeasurable
  have hm1 : Measurable fun ω => p * ∑ i ∈ Finset.range (ν ω), X i ω := by
    refine Measurable.const_mul ?_ p
    have : Measurable (Function.uncurry fun (k : ℕ) (ω : Ω) => ∑ i ∈ Finset.range k, X i ω) :=
      measurable_from_prod_countable_right fun k =>
        (Finset.measurable_sum (Finset.range k) fun i _ => hX i)
    exact this.comp (hν.prodMk measurable_id)
  have hm2 : Measurable fun ω => (n : ℝ) *
      (Finset.range n).inf' (Finset.nonempty_range_iff.2 hn.ne') fun i => X i ω := by
    refine Measurable.const_mul ?_ _
    refine measurable_of_Ioi fun y => ?_
    have : (fun ω => (Finset.range n).inf' (Finset.nonempty_range_iff.2 hn.ne') fun i => X i ω) ⁻¹'
        Ioi y = ⋂ i ∈ Finset.range n, X i ⁻¹' Ioi y := by
      ext ω; simp [Finset.lt_inf'_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => hX i measurableSet_Ioi
  have t1 : ∀ y, P.map (fun ω => p * ∑ i ∈ Finset.range (ν ω), X i ω) (Ioi (p * y)) =
      geomSum p (P.map (X 0)) (Ioi y) := fun y => by
    rw [Measure.map_apply hm1 measurableSet_Ioi, ← sum_tail hX hν hind hid hνX hp0 hp1 hlaw]
    congr 1; ext ω; simp [hp0]
  have t2 : ∀ y, P.map (fun ω => (n : ℝ) * (Finset.range n).inf'
      (Finset.nonempty_range_iff.2 hn.ne') fun i => X i ω) (Ioi (p * y)) =
      P.map (X 0) (Ioi (p / n * y)) ^ n := fun y => by
    rw [Measure.map_apply hm2 measurableSet_Ioi, ← min_tail hX hind hid]
    congr 1; ext ω
    simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
    rw [show p / n * y = p * y / n by ring, div_lt_iff₀ hn0,
      mul_comm (n : ℝ)]
  have hneg : P.map (X 0) (Iio 0) = 0 := by
    rw [Measure.map_apply (hX 0) measurableSet_Iio]
    rw [ae_iff] at hX0
    simpa [preimage, Iio] using hX0
  constructor
  · intro h y _
    rw [← t1, ← t2, h.map_eq]
  · intro h
    refine ⟨hm1.aemeasurable, hm2.aemeasurable, ?_⟩
    have := isProbabilityMeasure_map (μ := P) hm1.aemeasurable
    have := isProbabilityMeasure_map (μ := P) hm2.aemeasurable
    have htail : ∀ z, P.map (fun ω => p * ∑ i ∈ Finset.range (ν ω), X i ω) (Ioi z) =
        P.map (fun ω => (n : ℝ) * (Finset.range n).inf'
          (Finset.nonempty_range_iff.2 hn.ne') fun i => X i ω) (Ioi z) := by
      intro z
      rw [show z = p * (z / p) by field_simp, t1, t2]
      rcases lt_or_ge (z / p) 0 with hz | hz
      · have := geomSum_prob (μ := P.map (X 0)) hp0 hp1
        have a := (geomSum_renewal hneg hp0 hp1).one _ hz
        have b : P.map (X 0) (Ioi (p / n * (z / p))) = 1 := by
          rw [← prob_compl_eq_zero_iff measurableSet_Ioi]
          refine measure_mono_null (fun x hx => ?_) hneg
          simp only [compl_Ioi, mem_Iic, mem_Iio] at hx ⊢
          have : p / n * (z / p) < 0 := mul_neg_of_pos_of_neg (by positivity) hz
          linarith
        rw [b, one_pow]
        simpa [Measure.real, ENNReal.toReal_eq_one_iff] using a
      · exact h _ hz
    refine Measure.eq_of_cdf _ _ ?_
    ext z
    have := congrArg ENNReal.toReal (htail z)
    change Measure.real _ _ = Measure.real _ _ at this
    rw [tail_eq_cdf, tail_eq_cdf] at this
    linarith

/-- **Theorem 1.** `X 0, X 1, …` are independent, `≥ 0`, have the same law, and are not almost
surely 0. `ν` is independent of all of them, and `P(ν = k + 1) = p (1 - p)^k` for `k = 0, 1, …`.
If `p (X 0 + … + X (ν - 1))` and `n min(X 0, …, X (n - 1))` have the same law, then the `X i` are
exponential. -/
theorem geometric_sum_minimum (hX : ∀ i, Measurable (X i)) (hν : Measurable ν)
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hνX : IndepFun ν (fun ω i => X i ω) P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω) (hne : 0 < P {ω | 0 < X 0 ω})
    (hp0 : 0 < p) (hp1 : p < 1)
    (hlaw : ∀ k : ℕ, P {ω | ν ω = k + 1} = ENNReal.ofReal (p * (1 - p) ^ k))
    {n : ℕ} (hn : 0 < n)
    (h : IdentDistrib (fun ω => p * ∑ i ∈ Finset.range (ν ω), X i ω)
      (fun ω => n * (Finset.range n).inf' (Finset.nonempty_range_iff.2 hn.ne') fun i => X i ω)
      P P) :
    ∃ lam > 0, P.map (X 0) = expMeasure lam ∧
      ∀ x, 0 ≤ x → P {ω | x < X 0 ω} = ENNReal.ofReal (Real.exp (-(lam * x))) := by
  have hprob : IsProbabilityMeasure (P.map (X 0)) := isProbabilityMeasure_map (hX 0).aemeasurable
  have hneg : P.map (X 0) (Iio 0) = 0 := by
    rw [Measure.map_apply (hX 0) measurableSet_Iio]
    rw [ae_iff] at hX0
    simpa [preimage, Iio] using hX0
  have hzero : P.map (X 0) {0} < 1 := by
    refine lt_of_le_of_ne prob_le_one fun h1 => ?_
    rw [← prob_compl_eq_zero_iff (measurableSet_singleton 0)] at h1
    have h2 := measure_mono_null (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx) h1
    rw [Measure.map_apply (hX 0) measurableSet_Ioi] at h2
    exact hne.ne' h2
  obtain ⟨lam, hl, hlam⟩ := exponential_of_geomSum hneg hzero hp0 hp1 hn
    ((identDistrib_iff hX hν hind hid hνX hX0 hp0 hp1 hlaw hn).1 h)
  refine ⟨lam, hl, hlam, fun x hx => ?_⟩
  have h1 := expMeasure_tail hl hx
  rw [← hlam] at h1
  rw [← h1, ofReal_measureReal, Measure.map_apply (hX 0) measurableSet_Ioi]
  rfl

/-- **The converse.** If the `X i` are exponential, then the two laws are the same. -/
theorem geometric_sum_minimum_converse (hX : ∀ i, Measurable (X i)) (hν : Measurable ν)
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hνX : IndepFun ν (fun ω i => X i ω) P)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hlaw : ∀ k : ℕ, P {ω | ν ω = k + 1} = ENNReal.ofReal (p * (1 - p) ^ k))
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hl : 0 < lam) (hlam : P.map (X 0) = expMeasure lam) :
    IdentDistrib (fun ω => p * ∑ i ∈ Finset.range (ν ω), X i ω)
      (fun ω => n * (Finset.range n).inf' (Finset.nonempty_range_iff.2 hn.ne') fun i => X i ω)
      P P := by
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω := by
    have h1 := expMeasure_neg hl
    rw [← hlam, Measure.map_apply (hX 0) measurableSet_Iio] at h1
    rw [ae_iff]
    simpa [preimage, Iio] using h1
  rw [identDistrib_iff hX hν hind hid hνX hX0 hp0 hp1 hlaw hn, hlam]
  exact geomSum_expMeasure hp0 hp1 hn hl

end RandomVariables

end GeometricMinimum

#print axioms GeometricMinimum.exponential_of_geomSum
#print axioms GeometricMinimum.geomSum_expMeasure
#print axioms GeometricMinimum.geometric_sum_minimum
#print axioms GeometricMinimum.geometric_sum_minimum_converse
