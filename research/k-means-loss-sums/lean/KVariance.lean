import Mathlib

/-!
# The k-variance of a sum of two independent variables

`D_k(X)` is the infimum over all points `a_1, …, a_k` of `E min_i (X - a_i)²` (`kVar`, for the law of
`X`). K. Pärna and J. Lember (1995) conjectured `D_k(X + Y) ≥ D_k(X) + D_k(Y)` for independent
`X`, `Y`. This is false for every `k ≥ 2`. The law of `X + Y` is the convolution `μ ∗ ν`.

* `exists_same_law`: for every `k ≥ 2` a law `μ` with finitely many values and
  `D_k(μ ∗ μ) < D_k(μ) + D_k(μ)`.
* `exists_random_variables`: the same with independent random variables.
* `lower_bound`: what remains true, `D_k(X + Y) ≥ (D_k(X) + D_k(Y)) / (1 + √(1 - κ))`.
* `bestConst`, `bestConst_one`, `half_le_bestConst`, `bestConst_succ_le`, `bestConst_lt_two`,
  `bestConst_lt_three`: the best constant `C_k`, with `C_1 = 1`, `1/2 ≤ C_k`, `C_{k+1} ≤ C_k`,
  `C_k < 0.81` for `k ≥ 2` and `C_k < 0.777` for `k ≥ 3`.

The main step (`step`) gives both laws one more value, very far away and very unlikely.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace KVariance

/-! ## 1. Definitions and simple facts -/

/-- The `k`-variance of a law `μ` on the real numbers: the infimum over all points `a 0, …, a (k-1)`
of the integral of `min_i (x - a i)²`. -/
def kVar (k : ℕ) (μ : Measure ℝ) : ℝ :=
  ⨅ a : Fin k → ℝ, ∫ x, ⨅ i, (x - a i) ^ 2 ∂μ

/-- The squared distance from `x` to the next point of `a`. -/
def near {k : ℕ} (a : Fin k → ℝ) (x : ℝ) : ℝ := ⨅ i, (x - a i) ^ 2

lemma kVar_eq (k : ℕ) (μ : Measure ℝ) : kVar k μ = ⨅ a : Fin k → ℝ, ∫ x, near a x ∂μ := rfl

variable {k : ℕ} {μ ν : Measure ℝ}

lemma near_le (a : Fin k → ℝ) (x : ℝ) (i : Fin k) : near a x ≤ (x - a i) ^ 2 :=
  ciInf_le (Set.finite_range _).bddBelow i

lemma near_nonneg (a : Fin k → ℝ) (x : ℝ) : 0 ≤ near a x :=
  Real.iInf_nonneg fun _ => sq_nonneg _

lemma exists_near (hk : 0 < k) (a : Fin k → ℝ) (x : ℝ) : ∃ i, near a x = (x - a i) ^ 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => (x - a i) ^ 2)
  exact ⟨i, hi.symm⟩

lemma near_measurable (a : Fin k → ℝ) : Measurable (near a) :=
  Measurable.iInf fun i => by fun_prop

lemma near_bound (hk : 0 < k) (a : Fin k → ℝ) (x : ℝ) :
    near a x ≤ 2 * x ^ 2 + 2 * (a ⟨0, hk⟩) ^ 2 :=
  (near_le a x ⟨0, hk⟩).trans (by nlinarith [sq_nonneg (x + a ⟨0, hk⟩)])

lemma near_integrable [IsFiniteMeasure μ] (hk : 0 < k) (h : Integrable (fun x => x ^ 2) μ)
    (a : Fin k → ℝ) : Integrable (near a) μ := by
  refine ((h.const_mul 2).add (integrable_const (2 * (a ⟨0, hk⟩) ^ 2))).mono'
    (near_measurable a).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (near_nonneg a x)]
  exact near_bound hk a x

lemma bdd (k : ℕ) (μ : Measure ℝ) : BddBelow (range fun a : Fin k → ℝ => ∫ x, near a x ∂μ) :=
  ⟨0, by rintro _ ⟨a, rfl⟩; exact integral_nonneg (near_nonneg a)⟩

lemma kVar_le (a : Fin k → ℝ) : kVar k μ ≤ ∫ x, near a x ∂μ := ciInf_le (bdd k μ) a

lemma le_kVar {c : ℝ} (h : ∀ a : Fin k → ℝ, c ≤ ∫ x, near a x ∂μ) : c ≤ kVar k μ := le_ciInf h

lemma kVar_nonneg : 0 ≤ kVar k μ := le_kVar fun a => integral_nonneg (near_nonneg a)

lemma exists_lt {c : ℝ} (h : kVar k μ < c) : ∃ a : Fin k → ℝ, ∫ x, near a x ∂μ < c :=
  exists_lt_of_ciInf_lt h

/-- Second moments of a sum. -/
lemma sq_conv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν) :
    Integrable (fun x => x ^ 2) (μ ∗ ν) := by
  rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (((h.comp_fst ν).const_mul 2).add ((h'.comp_snd μ).const_mul 2)).mono' (by fun_prop)
    (Eventually.of_forall fun z => ?_)
  simp only [Function.comp, Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg (z.1 + z.2))]
  nlinarith [sq_nonneg (z.1 - z.2)]

lemma integral_near_conv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hk : 0 < k)
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν) (a : Fin k → ℝ) :
    ∫ z, near a z ∂(μ ∗ ν) = ∫ x, ∫ y, near a (x + y) ∂ν ∂μ :=
  integral_conv (near_integrable hk (sq_conv h h') a)

/-! ## 2. The far point -/

/-- The law `μ` with chance `1 - δ`, and the far point `M` with chance `δ`. -/
def far (δ M : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - δ) • μ + ENNReal.ofReal δ • Measure.dirac M

lemma far_prob [IsProbabilityMeasure μ] {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsProbabilityMeasure (far δ M μ) := ⟨by
  simp only [far, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]; simp⟩

lemma far_integrable {δ M : ℝ} {f : ℝ → ℝ} (h : Integrable f μ) : Integrable f (far δ M μ) :=
  (h.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

lemma far_integral {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {f : ℝ → ℝ} (h : Integrable f μ) :
    ∫ x, f x ∂(far δ M μ) = (1 - δ) * ∫ x, f x ∂μ + δ * f M := by
  rw [far, integral_add_measure (h.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  rfl

/-- A law with a finite set of values. -/
def FinSupp (μ : Measure ℝ) : Prop := ∃ s : Finset ℝ, μ (s : Set ℝ)ᶜ = 0

lemma far_finSupp {δ M : ℝ} (h : FinSupp μ) : FinSupp (far δ M μ) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨insert M s, ?_⟩
  have h1 : μ ((insert M s : Finset ℝ) : Set ℝ)ᶜ = 0 :=
    measure_mono_null (by intro x; simp) hs
  have h2 : (Measure.dirac M) ((insert M s : Finset ℝ) : Set ℝ)ᶜ = 0 := by
    rw [Measure.dirac_apply]; simp
  simp only [far, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, h1, h2]
  simp

/-- With one more point at `M`, the loss of the sum hardly grows. -/
lemma upper [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hk : 0 < k)
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν)
    {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    kVar (k + 1) (far δ M μ ∗ far δ M ν) ≤
      kVar k (μ ∗ ν) + δ * (∫ x, x ^ 2 ∂μ + ∫ x, x ^ 2 ∂ν) + δ ^ 2 * M ^ 2 := by
  have := far_prob (μ := μ) (M := M) h0 h1
  have := far_prob (μ := ν) (M := M) h0 h1
  suffices H : kVar (k + 1) (far δ M μ ∗ far δ M ν) - (δ * (∫ x, x ^ 2 ∂μ + ∫ x, x ^ 2 ∂ν) +
      δ ^ 2 * M ^ 2) ≤ kVar k (μ ∗ ν) by linarith
  refine le_kVar fun a => ?_
  set b : Fin (k + 1) → ℝ := Fin.cons M a with hb
  have hba : ∀ z, near b z ≤ near a z := fun z => by
    obtain ⟨i, hi⟩ := exists_near hk a z
    rw [hi]; simpa [hb] using near_le b z i.succ
  have hbM : ∀ z, near b z ≤ (z - M) ^ 2 := fun z => by simpa [hb] using near_le b z 0
  have hk1 := Nat.succ_pos k
  have I1 : ∀ c, Integrable (fun y => near b (c + y)) ν := fun c => by
    have : (fun y => near b (c + y)) = near fun i => b i - c := by
      funext y; simp only [near]; congr 1; funext i; ring
    rw [this]; exact near_integrable hk1 h' _
  have I2 : ∀ c, Integrable (fun x => near b (x + c)) μ := fun c => by
    have : (fun y => near b (y + c)) = near fun i => b i - c := by
      funext y; simp only [near]; congr 1; funext i; ring
    rw [this]; exact near_integrable hk1 h _
  have J : ∀ (d : Fin (k + 1) → ℝ), Integrable (fun x => ∫ y, near d (x + y) ∂ν) μ := fun d => by
    have := near_integrable hk1 (sq_conv h h') d
    rw [Measure.conv, integrable_map_measure (near_measurable d).aestronglyMeasurable
      (by fun_prop)] at this
    exact this.integral_prod_left
  have E := kVar_le (μ := far δ M μ ∗ far δ M ν) b
  rw [integral_near_conv hk1 (far_integrable h) (far_integrable h')] at E
  simp_rw [far_integral h0 h1 (I1 _)] at E
  have J' : Integrable (fun x => (1 - δ) * ∫ y, near b (x + y) ∂ν + δ * near b (x + M)) μ :=
    ((J b).const_mul _).add ((I2 M).const_mul _)
  rw [far_integral h0 h1 J',
    integral_add ((J b).const_mul _) ((I2 M).const_mul _), integral_const_mul, integral_const_mul,
    ← integral_near_conv hk1 h h'] at E
  have e1 : ∫ z, near b z ∂(μ ∗ ν) ≤ ∫ z, near a z ∂(μ ∗ ν) :=
    integral_mono (near_integrable hk1 (sq_conv h h') b) (near_integrable hk (sq_conv h h') a) hba
  have e2 : ∫ x, near b (x + M) ∂μ ≤ ∫ x, x ^ 2 ∂μ :=
    integral_mono (I2 M) h fun x => (hbM _).trans (by simp)
  have e3 : ∫ y, near b (M + y) ∂ν ≤ ∫ x, x ^ 2 ∂ν :=
    integral_mono (I1 M) h' fun x => (hbM _).trans (by simp)
  have e4 : near b (M + M) ≤ M ^ 2 := (hbM _).trans (by simp)
  have n1 : 0 ≤ ∫ z, near b z ∂(μ ∗ ν) := integral_nonneg (near_nonneg b)
  have n2 : 0 ≤ ∫ x, near b (x + M) ∂μ := integral_nonneg fun x => near_nonneg b _
  have n3 : 0 ≤ ∫ y, near b (M + y) ∂ν := integral_nonneg fun x => near_nonneg b _
  have g : 0 ≤ 1 - δ := by linarith
  have f1 : (1 - δ) * ((1 - δ) * ∫ z, near b z ∂(μ ∗ ν)) ≤ ∫ z, near b z ∂(μ ∗ ν) := by
    have : (1 - δ) * (1 - δ) ≤ 1 := by nlinarith
    nlinarith
  have f2 : (1 - δ) * (δ * ∫ x, near b (x + M) ∂μ) ≤ δ * ∫ x, near b (x + M) ∂μ := by
    nlinarith [mul_nonneg h0 n2, mul_nonneg h0 (mul_nonneg h0 n2)]
  have f3 : δ * ((1 - δ) * ∫ y, near b (M + y) ∂ν) ≤ δ * ∫ y, near b (M + y) ∂ν := by
    nlinarith [mul_nonneg h0 n3, mul_nonneg h0 (mul_nonneg h0 n3)]
  have f4 : δ * (δ * near b (M + M)) ≤ δ ^ 2 * M ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left e4 (mul_nonneg h0 h0)]
  nlinarith [mul_le_mul_of_nonneg_left e2 h0, mul_le_mul_of_nonneg_left e3 h0]

/-- The second moment outside `[-M/8, M/8]`. -/
def tail (M : ℝ) (μ : Measure ℝ) : ℝ := ∫ x, {x : ℝ | M / 8 < |x|}.indicator (fun x => x ^ 2) x ∂μ

lemma tail_set (M : ℝ) : MeasurableSet {x : ℝ | M / 8 < |x|} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- A point near `M` is of little use for `μ`. -/
lemma lower_aux [IsProbabilityMeasure μ] (hk : 0 < k) (h : Integrable (fun x => x ^ 2) μ)
    {M : ℝ} (hM : 0 < M) (a : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (hj : M / 2 ≤ a j) :
    kVar k μ ≤ ∫ x, near a x ∂μ + 9 * tail M μ := by
  have key : ∃ b : Fin k → ℝ, ∀ x, near b x ≤
      near a x + 9 * {x : ℝ | M / 8 < |x|}.indicator (fun x => x ^ 2) x := by
    by_cases hc : ∃ i : Fin k, |a (j.succAbove i)| ≤ M / 4
    · obtain ⟨i, hi⟩ := hc
      refine ⟨fun i => a (j.succAbove i), fun x => ?_⟩
      have b1 := near_le (fun i => a (j.succAbove i)) x i
      have ⟨u1, u2⟩ := abs_le.1 hi
      by_cases hx : M / 8 < |x|
      · rw [indicator_of_mem (by exact hx)]
        have : (x - a (j.succAbove i)) ^ 2 ≤ (3 * |x|) ^ 2 := by
          refine sq_le_sq' ?_ ?_ <;> linarith [neg_abs_le x, le_abs_self x]
        rw [mul_pow, sq_abs] at this
        linarith [near_nonneg a x]
      · rw [indicator_of_notMem (by exact hx)]
        have ⟨v1, v2⟩ := abs_le.1 (not_lt.1 hx)
        obtain ⟨l, hl⟩ := exists_near (Nat.succ_pos k) a x
        rw [hl, mul_zero, add_zero]
        by_cases hlj : l = j
        · subst hlj
          refine b1.trans ?_
          nlinarith
        · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
          exact near_le (fun i => a (j.succAbove i)) x l'
    · push Not at hc
      refine ⟨fun _ => 0, fun x => ?_⟩
      have b1 : near (fun _ : Fin k => (0 : ℝ)) x ≤ x ^ 2 := by
        simpa using near_le (fun _ : Fin k => (0 : ℝ)) x ⟨0, hk⟩
      by_cases hx : M / 8 < |x|
      · rw [indicator_of_mem (by exact hx)]
        nlinarith [near_nonneg a x, sq_nonneg x]
      · rw [indicator_of_notMem (by exact hx)]
        have ⟨v1, v2⟩ := abs_le.1 (not_lt.1 hx)
        obtain ⟨l, hl⟩ := exists_near (Nat.succ_pos k) a x
        rw [hl, mul_zero, add_zero]
        refine b1.trans ?_
        have : M / 4 < |a l| := by
          by_cases hlj : l = j
          · subst hlj; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            exact hc l'
        rcases lt_abs.1 this with h | h <;> nlinarith
  obtain ⟨b, hb⟩ := key
  have It := (h.indicator (tail_set M)).const_mul 9
  have Ia := near_integrable (Nat.succ_pos k) h a
  refine (kVar_le b).trans ((integral_mono (near_integrable hk h b) (Ia.add It) hb).trans ?_)
  rw [tail, ← integral_const_mul]
  exact (integral_add Ia It).le

lemma tail_nonneg (M : ℝ) : 0 ≤ tail M μ :=
  integral_nonneg fun x => indicator_nonneg (fun x _ => sq_nonneg x) x

lemma lower [IsProbabilityMeasure μ] (hk : 0 < k) (h : Integrable (fun x => x ^ 2) μ)
    {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hM : 0 < M) (hD : kVar k μ ≤ δ * M ^ 2 / 4) :
    (1 - δ) * kVar k μ - 9 * tail M μ ≤ kVar (k + 1) (far δ M μ) := by
  refine le_kVar fun a => ?_
  have ht := tail_nonneg (μ := μ) M
  have hD0 := kVar_nonneg (k := k) (μ := μ)
  have g : 0 ≤ 1 - δ := by linarith
  have n1 : 0 ≤ ∫ x, near a x ∂μ := integral_nonneg (near_nonneg a)
  rw [far_integral h0 h1 (near_integrable (Nat.succ_pos k) h a)]
  by_cases hc : ∃ j, M / 2 ≤ a j
  · obtain ⟨j, hj⟩ := hc
    have := mul_le_mul_of_nonneg_left (lower_aux hk h hM a j hj) g
    nlinarith [mul_nonneg h0 (near_nonneg a M), mul_nonneg h0 ht]
  · push Not at hc
    obtain ⟨l, hl⟩ := exists_near (Nat.succ_pos k) a M
    have : M ^ 2 / 4 ≤ near a M := by rw [hl]; nlinarith [hc l]
    nlinarith [mul_le_mul_of_nonneg_left this h0, mul_nonneg g n1, mul_nonneg h0 hD0]

lemma tail_tendsto (h : Integrable (fun x => x ^ 2) μ) {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => tail (M n) μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => {x : ℝ | M n / 8 < |x|}.indicator (fun x => x ^ 2) x) (f := fun _ => 0)
    (fun x => x ^ 2) (fun n => (h.indicator (tail_set _)).aestronglyMeasurable) h
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun x _ => sq_nonneg x) x)]
      exact indicator_le_self' (fun x _ => sq_nonneg x) x)
    (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hM.eventually_ge_atTop (8 * |x|)] with n hn
      rw [indicator_of_notMem]
      simp only [mem_ofPred_eq, not_lt]; linarith)
  simpa [tail] using this

/-- **The step from `k` to `k + 1`.** With a far and unlikely point in both laws, the `(k+1)`-variances
come as near as we like to the `k`-variances of the old laws, in the directions that matter. -/
theorem step [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hk : 0 < k)
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ M : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ kVar k μ - ε ≤ kVar (k + 1) (far δ M μ) ∧
      kVar k ν - ε ≤ kVar (k + 1) (far δ M ν) ∧
      kVar (k + 1) (far δ M μ ∗ far δ M ν) ≤ kVar k (μ ∗ ν) + ε := by
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hu
  have u0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have upos : ∀ n, 0 < u n := fun n => Nat.one_div_pos_of_nat
  have ule : ∀ n, u n ≤ 1 := fun n => by
    simp only [hu]; rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have uM : Tendsto (fun n => (u n ^ 3)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using u0.pow 3
    · exact Eventually.of_forall fun n => pow_pos (upos n) 3
  have L : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable (fun x => x ^ 2) ρ →
      ∀ᶠ n in atTop, kVar k ρ - ε ≤ kVar (k + 1) (far (u n ^ 4) (u n ^ 3)⁻¹ ρ) := by
    intro ρ _ hρ
    have t1 : Tendsto (fun n => (1 - u n ^ 4) * kVar k ρ - 9 * tail (u n ^ 3)⁻¹ ρ) atTop
        (𝓝 (kVar k ρ)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (u0.pow 4)).mul_const (kVar k ρ)).sub
        ((tail_tendsto hρ uM).const_mul 9)
    have t2 : Tendsto (fun n => 4 * kVar k ρ * u n ^ 2) atTop (𝓝 0) := by
      simpa using (u0.pow 2).const_mul (4 * kVar k ρ)
    filter_upwards [t1.eventually (eventually_gt_nhds (show kVar k ρ - ε < kVar k ρ by linarith)),
      t2.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with n h1 h2
    refine h1.le.trans (lower hk hρ (pow_pos (upos n) 4).le (pow_le_one₀ (upos n).le (ule n))
      (inv_pos.2 (pow_pos (upos n) 3)) ?_)
    have hn := upos n
    have : u n ^ 4 * ((u n ^ 3)⁻¹) ^ 2 = 1 / u n ^ 2 := by field_simp
    rw [this, div_div, le_div_iff₀ (by positivity)]
    linarith
  have t3 : Tendsto (fun n => u n ^ 4 * (∫ x, x ^ 2 ∂μ + ∫ x, x ^ 2 ∂ν) + u n ^ 2) atTop (𝓝 0) := by
    simpa using ((u0.pow 4).mul_const (∫ x, x ^ 2 ∂μ + ∫ x, x ^ 2 ∂ν)).add (u0.pow 2)
  obtain ⟨n, h1, h2, h3⟩ := ((L μ h).and ((L ν h').and (t3.eventually (eventually_lt_nhds hε)))).exists
  have hn := upos n
  refine ⟨u n ^ 4, (u n ^ 3)⁻¹, (pow_pos (upos n) 4).le, pow_le_one₀ (upos n).le (ule n), h1, h2, ?_⟩
  refine (upper hk h h' (pow_pos (upos n) 4).le (pow_le_one₀ (upos n).le (ule n))).trans ?_
  have : (u n ^ 4) ^ 2 * ((u n ^ 3)⁻¹) ^ 2 = u n ^ 2 := by field_simp
  rw [this]; linarith

/-! ## 3. Three values are enough for `k = 2` -/

/-- The law with the values `-1, 0, 1` and the chances `1/6, 4/6, 1/6`. -/
def three : Measure ℝ :=
  ENNReal.ofReal (1 / 6) • Measure.dirac (-1) + (ENNReal.ofReal (4 / 6) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 6) • Measure.dirac 1)

lemma three_integrable (f : ℝ → ℝ) : Integrable f three := by
  have : ∀ c x : ℝ, Integrable f (ENNReal.ofReal c • Measure.dirac x) := fun c x =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact (this _ _).add_measure ((this _ _).add_measure (this _ _))

lemma three_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂three = 1 / 6 * f (-1) + 4 / 6 * f 0 + 1 / 6 * f 1 := by
  have : ∀ c x : ℝ, Integrable f (ENNReal.ofReal c • Measure.dirac x) := fun c x =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [three, integral_add_measure (this _ _) ((this _ _).add_measure (this _ _)),
    integral_add_measure (this _ _) (this _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  ring

instance three_prob : IsProbabilityMeasure three := ⟨by
  simp only [three, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num)
    (by norm_num)]
  norm_num⟩

lemma three_finSupp : FinSupp three := by
  refine ⟨{-1, 0, 1}, ?_⟩
  simp [three]

lemma three_lower : 2 / 15 ≤ kVar 2 three := by
  refine le_kVar fun a => ?_
  rw [three_integral]
  obtain ⟨i, hi⟩ := exists_near (by norm_num) a (-1)
  obtain ⟨j, hj⟩ := exists_near (by norm_num) a 0
  obtain ⟨l, hl⟩ := exists_near (by norm_num) a 1
  rw [hi, hj, hl]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 0 + 1 / 5), sq_nonneg (a 1 + 1 / 5),
      sq_nonneg (a 0 - 1 / 5), sq_nonneg (a 1 - 1 / 5), sq_nonneg (1 - a 0), sq_nonneg (1 - a 1),
      sq_nonneg (1 + a 0), sq_nonneg (1 + a 1)]

lemma three_upper : kVar 2 (three ∗ three) ≤ 62 / 243 := by
  refine (kVar_le ![10 / 9, -10 / 27]).trans ?_
  rw [integral_near_conv (by norm_num) (three_integrable _) (three_integrable _)]
  simp only [three_integral]
  have p := fun x => near_le ![(10 / 9 : ℝ), -10 / 27] x 0
  have q := fun x => near_le ![(10 / 9 : ℝ), -10 / 27] x 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at p q
  have a1 := q (-1 + -1)
  have a2 := q (-1 + 0)
  have a3 := q (-1 + 1)
  have a4 := q (0 + -1)
  have a5 := q (0 + 0)
  have a6 := p (0 + 1)
  have a7 := q (1 + -1)
  have a8 := p (1 + 0)
  have a9 := p (1 + 1)
  norm_num at *
  linarith

/-! ## 4. The conjecture is false for every `k ≥ 2` -/

/-- **For every `k ≥ 2` there is a law `μ` with finitely many values such that the `k`-variance of
`X + Y`, for independent `X` and `Y` with this law, is less than the sum of their `k`-variances.** -/
theorem exists_same_law (k : ℕ) (hk : 2 ≤ k) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ FinSupp μ ∧ Integrable (fun x => x ^ 2) μ ∧
      kVar k (μ ∗ μ) < kVar k μ + kVar k μ := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨three, inferInstance, three_finSupp, three_integrable _,
      three_upper.trans_lt (by linarith [three_lower])⟩
  | succ k hk ih =>
    obtain ⟨μ, hμ, hf, hi, hlt⟩ := ih
    obtain ⟨δ, M, h0, h1, h2, -, h3⟩ := step (k := k) (by omega) hi hi
      (show 0 < (kVar k μ + kVar k μ - kVar k (μ ∗ μ)) / 4 by linarith)
    exact ⟨far δ M μ, far_prob h0 h1, far_finSupp hf, far_integrable hi, by linarith⟩

/-- The conjecture for two laws, in the form in which it was asked, is false for every `k ≥ 2`. -/
theorem conjecture_false (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable (fun x => x ^ 2) μ → Integrable (fun x => x ^ 2) ν →
      kVar k μ + kVar k ν ≤ kVar k (μ ∗ ν) := fun H => by
  obtain ⟨μ, hμ, -, hi, hlt⟩ := exists_same_law k hk
  exact absurd (H μ μ hμ hμ hi hi) (not_le.2 hlt)

/-- The `k`-variance of a random variable is the `k`-variance of its law. -/
lemma kVar_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) :
    ⨅ a : Fin k → ℝ, ∫ ω, ⨅ i, (X ω - a i) ^ 2 ∂P = kVar k (P.map X) := by
  rw [kVar_eq]
  congr 1; funext a
  rw [integral_map hX.aemeasurable (near_measurable a).aestronglyMeasurable]
  rfl

/-- **The same with random variables.** For every `k ≥ 2` there are independent `X` and `Y` with the
same law and finitely many values, such that the `k`-variance of `X + Y` is less than the sum of the
`k`-variances of `X` and `Y`. -/
theorem exists_random_variables (k : ℕ) (hk : 2 ≤ k) :
    ∃ (P : Measure (ℝ × ℝ)) (X Y : ℝ × ℝ → ℝ), IsProbabilityMeasure P ∧
      Measurable X ∧ Measurable Y ∧ IndepFun X Y P ∧ IdentDistrib X Y P P ∧
      (∃ s : Finset ℝ, ∀ᵐ ω ∂P, X ω ∈ s ∧ Y ω ∈ s) ∧
      ⨅ a : Fin k → ℝ, ∫ ω, ⨅ i, (X ω + Y ω - a i) ^ 2 ∂P <
        (⨅ a : Fin k → ℝ, ∫ ω, ⨅ i, (X ω - a i) ^ 2 ∂P) +
          ⨅ a : Fin k → ℝ, ∫ ω, ⨅ i, (Y ω - a i) ^ 2 ∂P := by
  obtain ⟨μ, hμ, ⟨s, hs⟩, hi, hlt⟩ := exists_same_law k hk
  have m1 : (μ.prod μ).map Prod.fst = μ := by simp
  have m2 : (μ.prod μ).map Prod.snd = μ := by simp
  have hs' : ∀ᵐ x ∂μ, x ∈ s := by rw [ae_iff]; exact hs
  refine ⟨μ.prod μ, Prod.fst, Prod.snd, inferInstance, measurable_fst, measurable_snd,
    indepFun_prod measurable_id measurable_id,
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by rw [m1, m2]⟩, ⟨s, ?_⟩, ?_⟩
  · exact (Measure.quasiMeasurePreserving_fst.ae hs').and
      (Measure.quasiMeasurePreserving_snd.ae hs')
  · rw [kVar_map measurable_fst, kVar_map measurable_snd, m1, m2]
    have := kVar_map (k := k) (P := μ.prod μ) (X := fun ω => ω.1 + ω.2) (by fun_prop)
    rw [this]; exact hlt

/-! ## 5. The variance, and the case `k = 1` -/

/-- The variance, as an integral. -/
lemma var_eq (μ : Measure ℝ) : Var[id; μ] = ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ := by
  rw [variance_eq_integral measurable_id.aemeasurable]; rfl

lemma id_integrable [IsProbabilityMeasure μ] (h : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun x : ℝ => x) μ :=
  ((integrable_const (1 : ℝ)).add h).mono' (by fun_prop) (Eventually.of_forall fun x => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg (x - 1)]⟩)

lemma shift_sq_integrable [IsProbabilityMeasure μ] (h : Integrable (fun x => x ^ 2) μ) (c : ℝ) :
    Integrable (fun x => (x - c) ^ 2) μ := by
  have : (fun x : ℝ => (x - c) ^ 2) = fun x => x ^ 2 - 2 * c * x + c ^ 2 := by funext x; ring
  rw [this]
  exact (h.sub ((id_integrable h).const_mul _)).add (integrable_const _)

lemma integral_shift [IsProbabilityMeasure μ] (h : Integrable (fun x => x ^ 2) μ) (c : ℝ) :
    ∫ x, (x - c) ^ 2 ∂μ = ∫ x, x ^ 2 ∂μ - 2 * c * ∫ x, x ∂μ + c ^ 2 := by
  have : (fun x : ℝ => (x - c) ^ 2) = fun x => x ^ 2 - 2 * c * x + c ^ 2 := by funext x; ring
  have i1 := (id_integrable h).const_mul (2 * c)
  have i2 : Integrable (fun x => x ^ 2 - 2 * c * x) μ := h.sub i1
  rw [this, integral_add i2 (integrable_const _), integral_sub h i1, integral_const_mul]
  simp

/-- `D_k(X) ≤ Var X`. -/
lemma kVar_le_var [IsProbabilityMeasure μ] (hk : 0 < k) (h : Integrable (fun x => x ^ 2) μ) :
    kVar k μ ≤ Var[id; μ] := by
  rw [var_eq]
  refine (kVar_le fun _ => ∫ y, y ∂μ).trans (integral_mono (near_integrable hk h _)
    (shift_sq_integrable h _) fun x => near_le (fun _ => ∫ y, y ∂μ) x ⟨0, hk⟩)

/-- The `1`-variance is the variance. -/
theorem kVar_one [IsProbabilityMeasure μ] (h : Integrable (fun x => x ^ 2) μ) :
    kVar 1 μ = Var[id; μ] := by
  refine le_antisymm (kVar_le_var one_pos h) (le_kVar fun a => ?_)
  have : ∀ x, near a x = (x - a 0) ^ 2 := fun x => by simp [near]
  simp_rw [this]
  rw [var_eq, integral_shift h, integral_shift h]
  nlinarith [sq_nonneg (a 0 - ∫ x, x ∂μ)]

/-- Variances of independent variables add up. -/
lemma var_conv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν) :
    Var[id; μ ∗ ν] = Var[id; μ] + Var[id; ν] := by
  have L : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable (fun x => x ^ 2) ρ →
      MemLp id 2 ρ := fun ρ _ hρ => (memLp_two_iff_integrable_sq (by fun_prop)).2 hρ
  have m1 : MemLp Prod.fst 2 (μ.prod ν) := (L μ h).comp_fst ν
  have m2 : MemLp Prod.snd 2 (μ.prod ν) := (L ν h').comp_snd μ
  have E := (indepFun_prod (μ := μ) (ν := ν) measurable_id measurable_id).variance_add m1 m2
  have e0 : Var[id; μ ∗ ν] = Var[Prod.fst + Prod.snd; μ.prod ν] := by
    rw [Measure.conv, variance_map (by fun_prop) (by fun_prop)]; rfl
  have e1 : Var[Prod.fst; μ.prod ν] = Var[id; μ] := by
    have := variance_map (μ := μ.prod ν) (X := id) (Y := Prod.fst) (by fun_prop) (by fun_prop)
    simpa using this.symm
  have e2 : Var[Prod.snd; μ.prod ν] = Var[id; ν] := by
    have := variance_map (μ := μ.prod ν) (X := id) (Y := Prod.snd) (by fun_prop) (by fun_prop)
    simpa using this.symm
  rw [e0, ← e1, ← e2]; exact E

/-! ## 6. A lower bound that is always true -/

/-- The part of the lower bound that uses one of the two variables: `R` is the error of the sum. -/
lemma half [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hk : 0 < k)
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν)
    (a : Fin k → ℝ) {R : ℝ → ℝ} (hR : Measurable R) (hRa : ∀ z, R z ^ 2 = near a z)
    (hRi : ∀ z, ∃ i, R z = z - a i) (m l : ℝ) :
    Integrable (fun z : ℝ × ℝ => R (z.1 + z.2) * (z.2 - m)) (μ.prod ν) ∧
    2 * l * ∫ z, R (z.1 + z.2) * (z.2 - m) ∂(μ.prod ν) ≤
      ∫ z, near a z ∂(μ ∗ ν) - kVar k μ + l ^ 2 * ∫ y, (y - m) ^ 2 ∂ν := by
  have i1 : Integrable (fun z : ℝ × ℝ => R (z.1 + z.2) ^ 2) (μ.prod ν) := by
    simp_rw [hRa]
    have := near_integrable hk (sq_conv h h') a
    rwa [Measure.conv, integrable_map_measure (near_measurable a).aestronglyMeasurable
      (by fun_prop)] at this
  have i2 : Integrable (fun z : ℝ × ℝ => (z.2 - m) ^ 2) (μ.prod ν) :=
    (shift_sq_integrable h' m).comp_snd μ
  have i3 : Integrable (fun z : ℝ × ℝ => R (z.1 + z.2) * (z.2 - m)) (μ.prod ν) := by
    refine (i1.add i2).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    generalize R (z.1 + z.2) = u, z.2 - m = v
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v],
      by nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]⟩
  refine ⟨i3, ?_⟩
  have e : (fun z : ℝ × ℝ => (R (z.1 + z.2) - l * (z.2 - m)) ^ 2) = fun z =>
      R (z.1 + z.2) ^ 2 - 2 * l * (R (z.1 + z.2) * (z.2 - m)) + l ^ 2 * (z.2 - m) ^ 2 := by
    funext z; ring
  have i4 : Integrable (fun z : ℝ × ℝ => (R (z.1 + z.2) - l * (z.2 - m)) ^ 2) (μ.prod ν) := by
    rw [e]; exact (i1.sub (i3.const_mul _)).add (i2.const_mul _)
  have key : kVar k μ ≤ ∫ z, (R (z.1 + z.2) - l * (z.2 - m)) ^ 2 ∂(μ.prod ν) := by
    rw [integral_prod_symm _ i4]
    have : ∫ _ : ℝ, kVar k μ ∂ν = kVar k μ := by simp
    rw [← this]
    refine integral_mono_ae (integrable_const _) i4.integral_prod_right ?_
    filter_upwards [i4.prod_left_ae] with y hy
    refine (kVar_le fun i => a i - y + l * (y - m)).trans
      (integral_mono (near_integrable hk h _) hy fun x => ?_)
    obtain ⟨i, hi⟩ := hRi (x + y)
    refine (near_le _ x i).trans (le_of_eq ?_)
    simp only [hi]; ring
  have i5 : Integrable (fun z : ℝ × ℝ => R (z.1 + z.2) ^ 2 -
      2 * l * (R (z.1 + z.2) * (z.2 - m))) (μ.prod ν) := i1.sub (i3.const_mul _)
  rw [e, integral_add i5 (i2.const_mul _), integral_sub i1 (i3.const_mul _),
    integral_const_mul, integral_const_mul] at key
  have e1 : ∫ z : ℝ × ℝ, R (z.1 + z.2) ^ 2 ∂(μ.prod ν) = ∫ z, near a z ∂(μ ∗ ν) := by
    simp_rw [hRa]
    rw [Measure.conv, integral_map (by fun_prop) (near_measurable a).aestronglyMeasurable]
  have e2 : ∫ z : ℝ × ℝ, (z.2 - m) ^ 2 ∂(μ.prod ν) = ∫ y, (y - m) ^ 2 ∂ν := by
    have := integral_fun_snd (μ := μ) (ν := ν) (fun y : ℝ => (y - m) ^ 2)
    simpa using this
  rw [e1, e2] at key
  linarith

/-- A measurable choice of the error `z - a i`, where `a i` is a nearest point. -/
lemma exists_error (hk : 0 < k) (a : Fin k → ℝ) : ∃ R : ℝ → ℝ, Measurable R ∧
    (∀ z, R z ^ 2 = near a z) ∧ ∀ z, ∃ i, R z = z - a i := by
  set e : ℕ → ℝ := fun n => if h : n < k then a ⟨n, h⟩ else a ⟨0, hk⟩ with he
  have hi : ∀ z, ∃ i, SimpleFunc.nearestPt e (k - 1) z = a i := fun z => by
    simp only [SimpleFunc.nearestPt, SimpleFunc.map_apply, he]
    split_ifs with h
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  refine ⟨fun z => z - SimpleFunc.nearestPt e (k - 1) z,
    measurable_id.sub (SimpleFunc.measurable _), fun z => ?_, fun z => ?_⟩
  · apply le_antisymm
    · obtain ⟨i, h⟩ := exists_near hk a z
      rw [h]
      have := SimpleFunc.edist_nearestPt_le e z (k := i) (N := k - 1) (by omega)
      rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq,
        Real.dist_eq] at this
      simp only [he, i.2, dif_pos] at this
      rw [abs_sub_comm, abs_sub_comm (a _)] at this
      exact sq_le_sq.2 this
    · obtain ⟨i, h⟩ := hi z
      simp only [h]; exact near_le a z i
  · obtain ⟨i, h⟩ := hi z
    exact ⟨i, by simp only [h]⟩

/-- Moving the points of a nearly best choice towards or away from `m` gains nearly nothing. -/
lemma nearly_centred [IsProbabilityMeasure μ] (hk : 0 < k) (h : Integrable (fun x => x ^ 2) μ)
    (a : Fin k → ℝ) {R : ℝ → ℝ} (hR : Measurable R) (hRa : ∀ z, R z ^ 2 = near a z)
    (hRi : ∀ z, ∃ i, R z = z - a i) (m s : ℝ) :
    kVar k μ ≤ ∫ z, near a z ∂μ - 2 * s * (∫ z, R z * (z - m) ∂μ - ∫ z, near a z ∂μ) +
      s ^ 2 * (2 * ∫ z, (z - m) ^ 2 ∂μ + 2 * ∫ z, near a z ∂μ) := by
  have i1 := near_integrable hk h a
  have i2 := shift_sq_integrable h m
  have i3 : Integrable (fun z => R z * (z - m)) μ := by
    refine (i1.add i2).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, ← hRa]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (R z + (z - m)), sq_nonneg (R z), sq_nonneg (z - m)],
      by nlinarith [sq_nonneg (R z - (z - m)), sq_nonneg (R z), sq_nonneg (z - m)]⟩
  have j1 := (i3.sub i1).const_mul (2 * s)
  have j2 := ((i2.const_mul 2).add (i1.const_mul 2)).const_mul (s ^ 2)
  have key : kVar k μ ≤ ∫ z, (near a z - 2 * s * (R z * (z - m) - near a z)) +
      s ^ 2 * (2 * (z - m) ^ 2 + 2 * near a z) ∂μ := by
    refine (kVar_le fun i => a i + s * (a i - m)).trans
      (integral_mono (near_integrable hk h _) ((i1.sub j1).add j2) fun z => ?_)
    obtain ⟨i, hi⟩ := hRi z
    refine (near_le _ z i).trans ?_
    have ha : a i = z - R z := by linarith
    simp only [← hRa, ha]
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (z - m + R z))]
  have e1 := integral_add (i1.sub j1) j2
  have e2 := integral_sub i1 j1
  have e3 := integral_sub i3 i1
  have e4 := integral_add (i2.const_mul 2) (i1.const_mul 2)
  simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul] at e1 e2 e3 e4
  rw [e1, e2, e3, e4] at key
  exact key

/-- The inequality (3) of the page, in the form of a family of linear inequalities. -/
lemma linear_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hk : 0 < k)
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν) (l : ℝ) :
    2 * l * kVar k (μ ∗ ν) ≤ 2 * kVar k (μ ∗ ν) - (kVar k μ + kVar k ν) +
      l ^ 2 * (Var[id; μ] + Var[id; ν]) := by
  set D := kVar k (μ ∗ ν) with hD
  set m₁ := ∫ x, x ∂μ
  set m₂ := ∫ x, x ∂ν
  set W := ∫ z, (z - (m₁ + m₂)) ^ 2 ∂(μ ∗ ν) with hW
  have hW0 : 0 ≤ W := integral_nonneg fun z => sq_nonneg _
  have hD0 : 0 ≤ D := kVar_nonneg
  set K := 1 + 2 * W + 2 * (D + 1) with hK
  have hc := sq_conv h h'
  have main : ∀ s : ℝ, 0 < s → s ≤ 1 →
      2 * l * D ≤ 2 * D - (kVar k μ + kVar k ν) + l ^ 2 * (Var[id; μ] + Var[id; ν]) +
        s * (2 + |l| * K + 2 * |l|) := by
    intro s hs hs1
    obtain ⟨a, ha⟩ := exists_lt (show kVar k (μ ∗ ν) < D + s ^ 2 by have := pow_pos hs 2; linarith)
    obtain ⟨R, hR, hRa, hRi⟩ := exists_error hk a
    set L := ∫ z, near a z ∂(μ ∗ ν) with hL
    have hLD : D ≤ L := kVar_le a
    obtain ⟨p1, p2⟩ := half hk h h' a hR hRa hRi m₂ l
    obtain ⟨q1, q2⟩ := half hk h' h a hR hRa hRi m₁ l
    rw [Measure.conv_comm, ← hL, ← var_eq] at q2
    rw [← hL, ← var_eq] at p2
    have hsw : ∫ z : ℝ × ℝ, R (z.1 + z.2) * (z.2 - m₁) ∂(ν.prod μ) =
        ∫ z : ℝ × ℝ, R (z.1 + z.2) * (z.1 - m₁) ∂(μ.prod ν) := by
      rw [← integral_prod_swap]
      simp only [Prod.fst_swap, Prod.snd_swap, add_comm]
    have q1' : Integrable (fun z : ℝ × ℝ => R (z.1 + z.2) * (z.1 - m₁)) (μ.prod ν) := by
      have := q1.swap
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp [Function.comp, add_comm]
    have T : ∫ z, R z * (z - (m₁ + m₂)) ∂(μ ∗ ν) =
        ∫ z : ℝ × ℝ, R (z.1 + z.2) * (z.1 - m₁) ∂(μ.prod ν) +
        ∫ z : ℝ × ℝ, R (z.1 + z.2) * (z.2 - m₂) ∂(μ.prod ν) := by
      rw [Measure.conv, integral_map (by fun_prop) (by fun_prop), ← integral_add q1' p1]
      congr 1; funext z; ring
    have c1 := nearly_centred hk hc a hR hRa hRi (m₁ + m₂) s
    have c2 := nearly_centred hk hc a hR hRa hRi (m₁ + m₂) (-s)
    rw [← hL, ← hD, ← hW] at c1 c2
    rw [hsw] at q2
    set B := ∫ z, R z * (z - (m₁ + m₂)) ∂(μ ∗ ν)
    have hL1 : L ≤ D + 1 := by nlinarith
    have hsK : s ^ 2 * (2 * W + 2 * L) ≤ s ^ 2 * (2 * W + 2 * (D + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    have b1 : 2 * |B - L| ≤ s * K := by
      have : s * (2 * |B - L|) ≤ s * (s * K) := by
        rcases abs_cases (B - L) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
      exact le_of_mul_le_mul_left this hs
    have b2 : 2 * l * B ≤ 2 * L - (kVar k μ + kVar k ν) +
        l ^ 2 * (Var[id; μ] + Var[id; ν]) := by rw [T]; linarith
    have b3 : 2 * l * (L - B) ≤ |l| * (s * K) := by
      calc 2 * l * (L - B) ≤ |2 * l * (L - B)| := le_abs_self _
        _ = |l| * (2 * |B - L|) := by
          rw [abs_mul, abs_mul, abs_sub_comm]; simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b1 (abs_nonneg l)
    have hss : s ^ 2 ≤ s := by nlinarith
    have b4 : 2 * l * (D - L) ≤ 2 * |l| * s := by
      have : |l| * (L - D) ≤ |l| * s := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg l)
      nlinarith [neg_abs_le l]
    nlinarith
  have lim : Tendsto (fun n : ℕ => 2 * D - (kVar k μ + kVar k ν) +
      l ^ 2 * (Var[id; μ] + Var[id; ν]) + (1 / ((n : ℝ) + 1)) * (2 + |l| * K + 2 * |l|)) atTop
      (𝓝 (2 * D - (kVar k μ + kVar k ν) + l ^ 2 * (Var[id; μ] + Var[id; ν]))) := by
    simpa using (tendsto_const_nhds (x := 2 * D - (kVar k μ + kVar k ν) +
      l ^ 2 * (Var[id; μ] + Var[id; ν]))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 + |l| * K + 2 * |l|))
  refine ge_of_tendsto' lim fun n => main _ Nat.one_div_pos_of_nat ?_
  rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]

/-- **The lower bound (Theorem 2 of the page).** Let `V = Var X + Var Y`, and let
`κ = (D_k(X) + D_k(Y)) / V` be the share of the variance that is left. Then `0 ≤ κ ≤ 1` and
`D_k(X + Y) ≥ (D_k(X) + D_k(Y)) / (1 + √(1 - κ))`. (If `V = 0`, then Lean has `κ = 0`, and all three
`k`-variances are 0.) -/
theorem lower_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hk : 1 ≤ k)
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν) (κ : ℝ)
    (hκ : κ = (kVar k μ + kVar k ν) / (Var[id; μ] + Var[id; ν])) :
    0 ≤ κ ∧ κ ≤ 1 ∧ (kVar k μ + kVar k ν) / (1 + √(1 - κ)) ≤ kVar k (μ ∗ ν) := by
  have v1 := kVar_le_var hk h
  have v2 := kVar_le_var hk h'
  have n1 := kVar_nonneg (k := k) (μ := μ)
  have n2 := kVar_nonneg (k := k) (μ := ν)
  have n3 := kVar_nonneg (k := k) (μ := μ ∗ ν)
  have B := linear_bound hk h h'
  set D := kVar k (μ ∗ ν)
  set S := kVar k μ + kVar k ν with hS
  set V := Var[id; μ] + Var[id; ν] with hV
  have hSV : S ≤ V := by linarith
  have hS0 : 0 ≤ S := by linarith
  rcases (hS0.trans hSV).eq_or_lt with hV0 | hV0
  · have : S = 0 := by linarith
    rw [hκ, this]; simp [n3]
  have k0 : 0 ≤ κ := by rw [hκ]; positivity
  have k1 : κ ≤ 1 := by rw [hκ]; exact (div_le_one hV0).2 hSV
  refine ⟨k0, k1, ?_⟩
  set w := √(1 - κ) with hw
  have w0 : 0 ≤ w := Real.sqrt_nonneg _
  have w2 : w ^ 2 = 1 - κ := Real.sq_sqrt (by linarith)
  have hSκ : S = V * (1 - w ^ 2) := by rw [w2, hκ]; field_simp; ring
  have b := B (D / V)
  have b' : D ^ 2 ≤ V * (2 * D - S) := by
    have e : 2 * (D / V) * D - (D / V) ^ 2 * V = D ^ 2 / V := by field_simp; ring
    have : D ^ 2 / V ≤ 2 * D - S := by linarith
    rw [div_le_iff₀ hV0] at this; linarith
  have b2 : (D - V) ^ 2 ≤ (V * w) ^ 2 := by rw [hSκ] at b'; nlinarith
  have b3 := (abs_le_of_sq_le_sq' b2 (by positivity)).1
  rw [div_le_iff₀ (by positivity), hSκ]
  nlinarith

/-- The factor is at least `1/2`. -/
theorem half_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hk : 1 ≤ k)
    (h : Integrable (fun x => x ^ 2) μ) (h' : Integrable (fun x => x ^ 2) ν) :
    1 / 2 * (kVar k μ + kVar k ν) ≤ kVar k (μ ∗ ν) := by
  obtain ⟨k0, -, hb⟩ := lower_bound hk h h' _ rfl
  refine le_trans ?_ hb
  have : √(1 - (kVar k μ + kVar k ν) / (Var[id; μ] + Var[id; ν])) ≤ 1 :=
    Real.sqrt_le_one.2 (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [kVar_nonneg (k := k) (μ := μ), kVar_nonneg (k := k) (μ := ν)]

/-! ## 7. The best constant -/

/-- `D_k(X + Y) ≥ c (D_k(X) + D_k(Y))` for all independent `X`, `Y` with finite variances. -/
def Valid (k : ℕ) (c : ℝ) : Prop :=
  ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable (fun x => x ^ 2) μ → Integrable (fun x => x ^ 2) ν →
    c * (kVar k μ + kVar k ν) ≤ kVar k (μ ∗ ν)

/-- The best constant `C_k`. -/
def bestConst (k : ℕ) : ℝ := sSup {c | Valid k c}

lemma Valid.of_succ {c : ℝ} (hk : 1 ≤ k) (H : Valid (k + 1) c) : Valid k c := by
  intro μ ν hμ hν h h'
  rcases le_total c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (add_nonneg kVar_nonneg kVar_nonneg)).trans kVar_nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, M, h0, h1, h2, h3, h4⟩ := step hk h h' (show 0 < η / (2 * c + 1) by positivity)
  have := H (far δ M μ) (far δ M ν) (far_prob h0 h1) (far_prob h0 h1) (far_integrable h)
    (far_integrable h')
  have g := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hc
  have e : η / (2 * c + 1) * (2 * c + 1) = η := by field_simp
  nlinarith

lemma valid_one : Valid 1 1 := fun μ ν hμ hν h h' => by
  rw [kVar_one h, kVar_one h', kVar_one (sq_conv h h'), var_conv h h', one_mul]

lemma Valid.le_one {c : ℝ} (hk : 1 ≤ k) (H : Valid k c) : c ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := three_integrable fun x => x ^ 2
    have A := H three three inferInstance inferInstance h h
    have hv : kVar 1 three = 1 / 3 := by
      rw [kVar_one h, var_eq, three_integral, three_integral]; norm_num
    rw [kVar_one (sq_conv h h), var_conv h h, ← kVar_one h, hv] at A
    linarith
  | succ k hk ih => exact ih (H.of_succ hk)

lemma valid_half (hk : 1 ≤ k) : Valid k (1 / 2) := fun _ _ _ _ h h' => half_bound hk h h'

lemma valid_bdd (hk : 1 ≤ k) : BddAbove {c | Valid k c} := ⟨1, fun _ H => H.le_one hk⟩

/-- The best constant is itself valid: the supremum is a maximum. -/
theorem valid_bestConst (hk : 1 ≤ k) : Valid k (bestConst k) := by
  intro μ ν hμ hν h h'
  rcases (add_nonneg (kVar_nonneg (k := k) (μ := μ)) (kVar_nonneg (k := k) (μ := ν))).eq_or_lt
    with h0 | h0
  · rw [← h0, mul_zero]; exact kVar_nonneg
  · rw [← le_div_iff₀ h0]
    exact csSup_le ⟨_, valid_half hk⟩ fun c hc => (le_div_iff₀ h0).2 (hc μ ν hμ hν h h')

theorem half_le_bestConst (hk : 1 ≤ k) : 1 / 2 ≤ bestConst k :=
  le_csSup (valid_bdd hk) (valid_half hk)

/-- `C_1 = 1`. -/
theorem bestConst_one : bestConst 1 = 1 :=
  le_antisymm (csSup_le ⟨_, valid_one⟩ fun _ H => H.le_one le_rfl)
    (le_csSup (valid_bdd le_rfl) valid_one)

/-- **`C_{k+1} ≤ C_k` for every `k ≥ 1`.** -/
theorem bestConst_succ_le (hk : 1 ≤ k) : bestConst (k + 1) ≤ bestConst k :=
  csSup_le_csSup (valid_bdd hk) ⟨_, valid_half (by omega)⟩ fun _ H => H.of_succ hk

lemma bestConst_anti {j : ℕ} (hj : 1 ≤ j) (hk : j ≤ k) : bestConst k ≤ bestConst j := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (bestConst_succ_le (by omega)).trans ih

/-! ## 8. Upper bounds for the best constant -/

/-- The law with the values `v` and the chances `w / W`, for the pairs `(w, v)` of a list. -/
def atoms (W : ℕ) : List (ℕ × ℤ) → Measure ℝ
  | [] => 0
  | p :: l => ENNReal.ofReal (p.1 / W) • Measure.dirac (p.2 : ℝ) + atoms W l

/-- The sum of `w * f v` over the pairs `(w, v)` of a list. -/
def lsum (f : ℝ → ℝ) : List (ℕ × ℤ) → ℝ
  | [] => 0
  | p :: l => p.1 * f p.2 + lsum f l

lemma atoms_integrable (f : ℝ → ℝ) (W : ℕ) (l : List (ℕ × ℤ)) : Integrable f (atoms W l) := by
  induction l with
  | nil => exact integrable_zero_measure
  | cons p l ih =>
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

lemma atoms_integral (f : ℝ → ℝ) (W : ℕ) (l : List (ℕ × ℤ)) :
    ∫ x, f x ∂(atoms W l) = lsum f l / W := by
  induction l with
  | nil => simp [atoms, lsum]
  | cons p l ih =>
    rw [atoms, lsum, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) (atoms_integrable f W l),
      ih, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring

lemma atoms_univ (W : ℕ) (l : List (ℕ × ℤ)) :
    atoms W l univ = ENNReal.ofReal (((l.map Prod.fst).sum : ℕ) / W) := by
  induction l with
  | nil => simp [atoms]
  | cons p l ih =>
    rw [atoms, Measure.coe_add, Pi.add_apply, ih, Measure.coe_smul, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp; ring

lemma atoms_prob {W : ℕ} {l : List (ℕ × ℤ)} (h : (l.map Prod.fst).sum = W) (hW : W ≠ 0) :
    IsProbabilityMeasure (atoms W l) := ⟨by
  rw [atoms_univ, h, div_self (by exact_mod_cast hW)]; simp⟩

lemma lsum_mono {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) (l : List (ℕ × ℤ)) : lsum f l ≤ lsum g l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih => exact add_le_add (mul_le_mul_of_nonneg_left (h _) (by positivity)) ih

/-- Goes through all ways to give the values of a list to two points, or to three if `t` is true.
`W`, `S` are the weight and the weighted sum of the values that a point has, `Q` is the weighted sum
of all squares so far. At the end, `d` times the loss with the best places must be at least `B`. -/
def check (t : Bool) (B d : ℤ) : List (ℕ × ℤ) → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | [], W₀, S₀, W₁, S₁, W₂, S₂, Q =>
    let u₀ := if W₀ = 0 then 1 else W₀
    let u₁ := if W₁ = 0 then 1 else W₁
    let u₂ := if W₂ = 0 then 1 else W₂
    decide ((0 < W₀ ∨ W₀ = 0 ∧ S₀ = 0) ∧ (0 < W₁ ∨ W₁ = 0 ∧ S₁ = 0) ∧ (0 < W₂ ∨ W₂ = 0 ∧ S₂ = 0) ∧
      B * (u₀ * u₁ * u₂) ≤
        d * (Q * (u₀ * u₁ * u₂) - S₀ ^ 2 * (u₁ * u₂) - S₁ ^ 2 * (u₀ * u₂) - S₂ ^ 2 * (u₀ * u₁)))
  | (w, v) :: l, W₀, S₀, W₁, S₁, W₂, S₂, Q =>
    check t B d l (W₀ + w) (S₀ + w * v) W₁ S₁ W₂ S₂ (Q + w * v ^ 2) &&
    check t B d l W₀ S₀ (W₁ + w) (S₁ + w * v) W₂ S₂ (Q + w * v ^ 2) &&
    (!t || check t B d l W₀ S₀ W₁ S₁ (W₂ + w) (S₂ + w * v) (Q + w * v ^ 2))

lemma block {W S : ℤ} (h : 0 < W ∨ W = 0 ∧ S = 0) (a : ℝ) :
    0 < ((if W = 0 then 1 else W : ℤ) : ℝ) ∧
      -((S : ℝ) ^ 2 / ((if W = 0 then 1 else W : ℤ) : ℝ)) ≤ W * a ^ 2 - 2 * S * a := by
  rcases h with h | ⟨rfl, rfl⟩
  · rw [if_neg h.ne']
    have hW : (0 : ℝ) < W := by exact_mod_cast h
    refine ⟨hW, ?_⟩
    have : (W : ℝ) * a ^ 2 - 2 * S * a + S ^ 2 / W = (W * a - S) ^ 2 / W := by field_simp; ring
    have : 0 ≤ ((W : ℝ) * a - S) ^ 2 / W := by positivity
    linarith
  · simp

lemma check_sound {t : Bool} {B d : ℤ} (hd : 0 ≤ d) {m : ℝ → ℝ} {a b c : ℝ}
    (hm : ∀ x, m x = (x - a) ^ 2 ∨ m x = (x - b) ^ 2 ∨ (t = true ∧ m x = (x - c) ^ 2))
    (l : List (ℕ × ℤ)) : ∀ W₀ S₀ W₁ S₁ W₂ S₂ Q : ℤ, check t B d l W₀ S₀ W₁ S₁ W₂ S₂ Q = true →
      (B : ℝ) ≤ d * (lsum m l + Q + (W₀ * a ^ 2 - 2 * S₀ * a) + (W₁ * b ^ 2 - 2 * S₁ * b) +
        (W₂ * c ^ 2 - 2 * S₂ * c)) := by
  induction l with
  | nil =>
    intro W₀ S₀ W₁ S₁ W₂ S₂ Q h
    simp only [check, decide_eq_true_eq] at h
    obtain ⟨h0, h1, h2, h⟩ := h
    obtain ⟨p0, q0⟩ := block h0 a
    obtain ⟨p1, q1⟩ := block h1 b
    obtain ⟨p2, q2⟩ := block h2 c
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
    have h' := (Int.cast_le (R := ℝ)).2 h
    generalize (if W₀ = 0 then 1 else W₀ : ℤ) = u₀ at *
    generalize (if W₁ = 0 then 1 else W₁ : ℤ) = u₁ at *
    generalize (if W₂ = 0 then 1 else W₂ : ℤ) = u₂ at *
    push_cast at h'
    have e : (B : ℝ) ≤ d * (Q - (S₀ : ℝ) ^ 2 / u₀ - (S₁ : ℝ) ^ 2 / u₁ - (S₂ : ℝ) ^ 2 / u₂) := by
      refine le_of_mul_le_mul_right (h'.trans (le_of_eq ?_))
        (mul_pos (mul_pos p0 p1) p2)
      field_simp
    refine e.trans (mul_le_mul_of_nonneg_left ?_ hd')
    simp only [lsum]; linarith
  | cons p l ih =>
    obtain ⟨w, v⟩ := p
    intro W₀ S₀ W₁ S₁ W₂ S₂ Q h
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    simp only [lsum]
    rcases hm v with e | e | ⟨ht, e⟩
    · refine (ih _ _ _ _ _ _ _ h0).trans (le_of_eq ?_)
      rw [e]; push_cast; ring
    · refine (ih _ _ _ _ _ _ _ h1).trans (le_of_eq ?_)
      rw [e]; push_cast; ring
    · refine (ih _ _ _ _ _ _ _ (h2.resolve_left (by simp [ht]))).trans (le_of_eq ?_)
      rw [e]; push_cast; ring

lemma lower_two {W : ℕ} (hW : 0 < W) {l : List (ℕ × ℤ)} {B d : ℤ} (hd : 0 < d)
    (h : check false B d l 0 0 0 0 0 0 0 = true) : (B : ℝ) / (d * W) ≤ kVar 2 (atoms W l) := by
  refine le_kVar fun a => ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have := check_sound (m := near a) (a := a 0) (b := a 1) (c := 0) hd.le (fun x => by
    obtain ⟨i, hi⟩ := exists_near (by norm_num) a x
    fin_cases i <;> simp_all) l _ _ _ _ _ _ _ h
  rw [atoms_integral, div_le_div_iff₀ (by positivity) hW']
  norm_num at this
  nlinarith

lemma lower_three {W : ℕ} (hW : 0 < W) {l : List (ℕ × ℤ)} {B d : ℤ} (hd : 0 < d)
    (h : check true B d l 0 0 0 0 0 0 0 = true) : (B : ℝ) / (d * W) ≤ kVar 3 (atoms W l) := by
  refine le_kVar fun a => ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have := check_sound (m := near a) (a := a 0) (b := a 1) (c := a 2) hd.le (fun x => by
    obtain ⟨i, hi⟩ := exists_near (by norm_num) a x
    fin_cases i <;> simp_all) l _ _ _ _ _ _ _ h
  rw [atoms_integral, div_le_div_iff₀ (by positivity) hW']
  norm_num at this
  nlinarith

lemma upper_atoms (hk : 0 < k) {W W' : ℕ} {l l' : List (ℕ × ℤ)}
    [IsProbabilityMeasure (atoms W l)] [IsProbabilityMeasure (atoms W' l')] (a : Fin k → ℝ)
    {g : ℝ → ℝ} (hg : ∀ x, near a x ≤ g x) :
    kVar k (atoms W l ∗ atoms W' l') ≤ lsum (fun x => lsum (fun y => g (x + y)) l' / W') l / W := by
  refine (kVar_le a).trans ?_
  rw [integral_near_conv hk (atoms_integrable _ _ _) (atoms_integrable _ _ _)]
  simp only [atoms_integral]
  exact div_le_div_of_nonneg_right (lsum_mono (fun x => div_le_div_of_nonneg_right
    (lsum_mono (fun y => hg _) _) (by positivity)) _) (by positivity)

/-- The law of `X` for `k = 2`: total weight 18. -/
def lawX : List (ℕ × ℤ) := [(3, -3), (3, 3), (5, -15), (5, 15), (1, -71), (1, 71)]
/-- The law of `Y` for `k = 2`: total weight 23. -/
def lawY : List (ℕ × ℤ) := [(3, 0), (3, -7), (3, 7), (7, -39), (7, 39)]
/-- The law of `X` and of `Y` for `k = 3`: total weight 118. -/
def lawZ : List (ℕ × ℤ) :=
  [(28, -14), (28, 14), (11, -28), (11, 28), (13, -48), (13, 48), (7, -123), (7, 123)]

lemma X_lower : (63424 : ℝ) / (9 * 18) ≤ kVar 2 (atoms 18 lawX) := by
  have := lower_two (W := 18) (B := 63424) (d := 9) (by norm_num) (by norm_num)
    (by decide +kernel : check false 63424 9 lawX 0 0 0 0 0 0 0 = true)
  norm_num at this ⊢; exact this

lemma Y_lower : (100527 : ℝ) / (16 * 23) ≤ kVar 2 (atoms 23 lawY) := by
  have := lower_two (W := 23) (B := 100527) (d := 16) (by norm_num) (by norm_num)
    (by decide +kernel : check false 100527 16 lawY 0 0 0 0 0 0 0 = true)
  norm_num at this ⊢; exact this

lemma Z_lower : (60900456 : ℝ) / (767 * 118) ≤ kVar 3 (atoms 118 lawZ) := by
  have := lower_three (W := 118) (B := 60900456) (d := 767) (by norm_num) (by norm_num)
    (by decide +kernel : check true 60900456 767 lawZ 0 0 0 0 0 0 0 = true)
  norm_num at this ⊢; exact this

instance : IsProbabilityMeasure (atoms 18 lawX) := atoms_prob (by decide) (by norm_num)
instance : IsProbabilityMeasure (atoms 23 lawY) := atoms_prob (by decide) (by norm_num)
instance : IsProbabilityMeasure (atoms 118 lawZ) := atoms_prob (by decide) (by norm_num)

lemma XY_upper : kVar 2 (atoms 18 lawX ∗ atoms 23 lawY) ≤ 23068076 / 42849 := by
  refine (upper_atoms (by norm_num) ![-6829 / 207, 6829 / 207]
    (g := fun x => if x ≤ 0 then (x + 6829 / 207) ^ 2 else (x - 6829 / 207) ^ 2) fun x => ?_).trans ?_
  · split_ifs
    · refine (near_le _ x 0).trans (le_of_eq ?_); simp; ring
    · exact near_le _ x 1
  · norm_num [lawX, lawY, lsum]

lemma ZZ_upper : kVar 3 (atoms 118 lawZ ∗ atoms 118 lawZ) ≤ 1045.6 := by
  refine (upper_atoms (by norm_num) ![-100, 0, 100]
    (g := fun x => if x ≤ -50 then (x + 100) ^ 2 else if x ≤ 50 then x ^ 2 else (x - 100) ^ 2)
    fun x => ?_).trans ?_
  · split_ifs
    · refine (near_le _ x 0).trans (le_of_eq ?_); simp
    · refine (near_le _ x 1).trans (le_of_eq ?_); simp
    · exact near_le _ x 2
  · norm_num [lawZ, lsum]

/-- **`C_k < 0.81` for every `k ≥ 2`.** -/
theorem bestConst_lt_two (hk : 2 ≤ k) : bestConst k < 0.81 := by
  refine (bestConst_anti (by norm_num) hk).trans_lt ?_
  have H := valid_bestConst (k := 2) (by norm_num) (atoms 18 lawX) (atoms 23 lawY) inferInstance
    inferInstance (atoms_integrable _ _ _) (atoms_integrable _ _ _)
  have h0 := half_le_bestConst (k := 2) (by norm_num)
  have := mul_le_mul_of_nonneg_left (add_le_add X_lower Y_lower) (by linarith : 0 ≤ bestConst 2)
  have := this.trans (H.trans XY_upper)
  norm_num at this ⊢
  linarith

/-- **`C_k < 0.777` for every `k ≥ 3`.** -/
theorem bestConst_lt_three (hk : 3 ≤ k) : bestConst k < 0.777 := by
  refine (bestConst_anti (by norm_num) hk).trans_lt ?_
  have H := valid_bestConst (k := 3) (by norm_num) (atoms 118 lawZ) (atoms 118 lawZ) inferInstance
    inferInstance (atoms_integrable _ _ _) (atoms_integrable _ _ _)
  have h0 := half_le_bestConst (k := 3) (by norm_num)
  have := mul_le_mul_of_nonneg_left (add_le_add Z_lower Z_lower) (by linarith : 0 ≤ bestConst 3)
  have := this.trans (H.trans ZZ_upper)
  norm_num at this ⊢
  linarith

#print axioms exists_same_law
#print axioms conjecture_false
#print axioms exists_random_variables
#print axioms kVar_one
#print axioms lower_bound
#print axioms half_bound
#print axioms valid_bestConst
#print axioms half_le_bestConst
#print axioms bestConst_one
#print axioms bestConst_succ_le
#print axioms bestConst_lt_two
#print axioms bestConst_lt_three

end KVariance
