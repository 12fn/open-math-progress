import Mathlib

/-!
# The slowest and the fastest convex slide

A particle slides without friction from `(0, 1)` to `(b, 0)`, with the speed `√(1 - y)` at the height `y`.
A slide is a continuous convex function `y` on `[0, b]` with `y 0 = 1`, `y b = 0` and `y ≥ 0`
(`IsSlide`). Its time is `∫ √(1 + y'²) / √(1 - y)` (`time`).

* `ramm`: the three statements conjectured by A. G. Ramm (1999).
* `IsSlide.time_le`, `isLUB_times`: the supremum of the times is `max (2 √(1 + b²)) (2 + b)`.
* `IsSlide.time_lt`: for `b < 4/3` it is not reached. `isGreatest_chord`: for `b ≥ 4/3` the chord reaches it.
* `isLeast_cycloid`, `isLeast_level`, `exists_angle`: the fastest slides and their times.
* `IsSlide.lt_time_of_contDiffOn`: for `b > π/2` no slide with two continuous derivatives is the fastest.
* `IsSlide.time_aux`: the integral in `time` exists for every slide.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ConvexSlide

/-- A slide from `(0, 1)` to `(b, 0)`: continuous and convex, never below the ground. It then lies
below the chord by itself, see `IsSlide.le_chord`. -/
structure IsSlide (b : ℝ) (y : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Icc 0 b) y
  cont : ContinuousOn y (Icc 0 b)
  top : y 0 = 1
  bottom : y b = 0
  nonneg : ∀ x ∈ Icc 0 b, 0 ≤ y x

/-- The time of a particle that starts at rest: length element divided by speed, in units with
`2 g = 1`. A convex function has a derivative at all but countably many places. -/
def time (b : ℝ) (y : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..b, √(1 + deriv y x ^ 2) / √(1 - y x)

variable {b : ℝ} {y : ℝ → ℝ}

/-- steepness: minus the right derivative -/
def steep (y : ℝ → ℝ) (x : ℝ) : ℝ := -derivWithin y (Ioi x) x

lemma measurable_steep (y : ℝ → ℝ) : Measurable (steep y) :=
  (measurable_derivWithin_Ioi y).neg

namespace IsSlide

/-- the slide is below the chord -/
lemma le_chord (hb : 0 < b) (h : IsSlide b y) {x : ℝ} (hx : x ∈ Icc 0 b) : y x ≤ 1 - x / b := by
  have h1 := h.convex.2 (left_mem_Icc.2 hb.le) (right_mem_Icc.2 hb.le)
    (show 0 ≤ 1 - x / b by rw [sub_nonneg, div_le_one hb]; exact hx.2)
    (div_nonneg hx.1 hb.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h.top, h.bottom, mul_one, add_zero] at h1
  rwa [div_mul_cancel₀ _ hb.ne'] at h1

lemma lt_one (hb : 0 < b) (h : IsSlide b y) {x : ℝ} (hx : x ∈ Ioc 0 b) : y x < 1 := by
  have := h.le_chord hb ⟨hx.1.le, hx.2⟩
  have : 0 < x / b := div_pos hx.1 hb
  linarith

lemma hasDeriv (h : IsSlide b y) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    HasDerivWithinAt y (-steep y x) (Ioi x) x := by
  rw [steep, neg_neg]
  exact h.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Icc])

lemma steep_mul_ge (h : IsSlide b y) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    y x ≤ steep y x * (b - x) := by
  have h1 := h.convex.rightDeriv_le_slope_of_mem_interior (x := x) (y := b)
    (by rwa [interior_Icc]) (right_mem_Icc.2 (hx.1.trans hx.2).le) hx.2
  have h2 : 0 < b - x := sub_pos.2 hx.2
  rw [slope_def_field, h.bottom, le_div_iff₀ h2] at h1
  unfold steep; linarith

lemma steep_nonneg (h : IsSlide b y) {x : ℝ} (hx : x ∈ Ioo 0 b) : 0 ≤ steep y x := by
  have h1 := h.steep_mul_ge hx
  have h2 := h.nonneg x ⟨hx.1.le, hx.2.le⟩
  exact nonneg_of_mul_nonneg_left (h2.trans h1) (sub_pos.2 hx.2)

lemma eq_zero_of_steep (h : IsSlide b y) {x : ℝ} (hx : x ∈ Ioo 0 b) (h0 : steep y x = 0) :
    y x = 0 := by
  have h1 := h.steep_mul_ge hx
  rw [h0, zero_mul] at h1
  exact le_antisymm h1 (h.nonneg x ⟨hx.1.le, hx.2.le⟩)

lemma steep_anti (h : IsSlide b y) : AntitoneOn (steep y) (Ioo 0 b) := by
  have := h.convex.monotoneOn_rightDeriv
  rw [interior_Icc] at this
  exact fun a ha c hc hac => neg_le_neg (this ha hc hac)

/-- the fundamental theorem along the slide -/
lemma ftc (hb : 0 < b) (h : IsSlide b y) {Φ φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Icc 0 1))
    (hd : ∀ z ∈ Ioc (0 : ℝ) 1, HasDerivAt Φ (φ z) z) (h0 : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ φ z)
    {c : ℝ} (hc : c ∈ Icc 0 b) :
    ∫⁻ x in Ioo c b, ENNReal.ofReal (φ (1 - y x) * steep y x)
      = ENNReal.ofReal (Φ 1 - Φ (1 - y c)) := by
  have hsub : Icc c b ⊆ Icc 0 b := Icc_subset_Icc_left hc.1
  have hsub' : Ioo c b ⊆ Ioo 0 b := Ioo_subset_Ioo_left hc.1
  have hmem : ∀ x ∈ Ioo c b, 1 - y x ∈ Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨sub_pos.2 (h.lt_one hb ⟨(hsub' hx).1, hx.2.le⟩), by
      linarith [h.nonneg x (hsub ⟨hx.1.le, hx.2.le⟩)]⟩
  have hcont : ContinuousOn (fun x => Φ (1 - y x)) (Icc c b) := by
    refine hΦ.comp (continuousOn_const.sub (h.cont.mono hsub)) fun x hx => ?_
    have h1 := h.nonneg x (hsub hx)
    have h2 := h.le_chord hb (hsub hx)
    have h3 : 0 ≤ x / b := div_nonneg (hsub hx).1 hb.le
    exact ⟨by linarith, by linarith⟩
  have hder : ∀ x ∈ Ioo c b, HasDerivWithinAt (fun x => Φ (1 - y x))
      (φ (1 - y x) * steep y x) (Ioi x) x := by
    intro x hx
    have h1 := (h.hasDeriv (hsub' hx)).const_sub 1
    rw [neg_neg] at h1
    exact (hd _ (hmem x hx)).comp_hasDerivWithinAt x h1
  have hpos : ∀ x ∈ Ioo c b, 0 ≤ φ (1 - y x) * steep y x := fun x hx =>
    mul_nonneg (h0 _ (hmem x hx)) (h.steep_nonneg (hsub' hx))
  have hint := intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hder hpos
  have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hc.2 hcont hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.2).2 hint)
  rw [intervalIntegral.integral_of_le hc.2, integral_Ioc_eq_integral_Ioo, h.bottom, sub_zero] at heq
  rw [← heq, ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)]
  exact (ae_restrict_mem measurableSet_Ioo).mono hpos

/-- where the slide is flatter than `1/l`: an interval that ends at `b` -/
lemma flat_part (hb : 0 < b) (h : IsSlide b y) {l : ℝ} (hl : 0 < l) :
    ∃ c ∈ Icc 0 b, ({x | l * steep y x < 1} ∩ Ioo 0 b : Set ℝ) =ᵐ[volume] Ioo c b := by
  set A : Set ℝ := {x | l * steep y x < 1} ∩ Ioo 0 b with hA
  have hbdd : BddBelow (insert b A) := ⟨0, by
    rintro x (rfl | hx); exacts [hb.le, hx.2.1.le]⟩
  have hne : (insert b A).Nonempty := ⟨b, mem_insert _ _⟩
  refine ⟨sInf (insert b A), ⟨le_csInf hne ?_, csInf_le hbdd (mem_insert _ _)⟩, ?_⟩
  · rintro x (rfl | hx); exacts [hb.le, hx.2.1.le]
  have h0 : 0 ≤ sInf (insert b A) := le_csInf hne (by
    rintro x (rfl | hx); exacts [hb.le, hx.2.1.le])
  have h1 : Ioo (sInf (insert b A)) b ⊆ A := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := (csInf_lt_iff hbdd hne).1 hx.1
    rcases hz with rfl | hz
    · exact absurd hx.2 (not_lt.2 hzx.le)
    have hx0 : x ∈ Ioo 0 b := ⟨hz.2.1.trans hzx, hx.2⟩
    exact ⟨(mul_le_mul_of_nonneg_left (h.steep_anti hz.2 hx0 hzx.le) hl.le).trans_lt hz.1, hx0⟩
  have h2 : A ⊆ Ico (sInf (insert b A)) b := fun x hx =>
    ⟨csInf_le hbdd (mem_insert_of_mem _ hx), hx.2.2⟩
  exact (LE.le.eventuallyLE h2).trans Ioo_ae_eq_Ico.symm.le |>.antisymm
    (LE.le.eventuallyLE h1)

end IsSlide

/-! ## Inequalities between numbers -/

/-- `t` is the square root of the depth at which the vertical drop ends -/
lemma two_piece (hb : 0 < b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    √((1 - t ^ 2) ^ 2 + b ^ 2) ≤ (1 + t) * ((1 - t) * √(1 + b ^ 2) + t * (b / 2)) := by
  set A := √(1 + b ^ 2)
  have hA : A ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hAb : b ≤ A := Real.le_sqrt_of_sq_le (by linarith)
  have hR : 0 ≤ (1 - t) * A + t * (b / 2) :=
    add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) hR, ?_⟩
  -- the vector (1 - t, b (1 - t/2)) is shorter than (1 - t) A + t b / 2
  have h1 : (1 - t) ^ 2 + (b * (1 - t / 2)) ^ 2 ≤ ((1 - t) * A + t * (b / 2)) ^ 2 := by
    have : 0 ≤ (1 - t) * t * b * (A - b) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ht0) hb.le) (by linarith)
    nlinarith
  have h2 : b ≤ (1 + t) * (b * (1 - t / 2)) := by nlinarith [mul_nonneg hb.le (mul_nonneg ht0 (sub_nonneg.2 ht1))]
  calc (1 - t ^ 2) ^ 2 + b ^ 2 ≤ (1 - t ^ 2) ^ 2 + ((1 + t) * (b * (1 - t / 2))) ^ 2 := by
        gcongr
    _ = (1 + t) ^ 2 * ((1 - t) ^ 2 + (b * (1 - t / 2)) ^ 2) := by ring
    _ ≤ (1 + t) ^ 2 * ((1 - t) * A + t * (b / 2)) ^ 2 := by gcongr
    _ = _ := by ring

/-- `1 + G b (1 - s) * u` with `u = b / (1 - s)` is `√(1 + u²)`: one drop to the depth `s` -/
def G (b r : ℝ) : ℝ := (√(r ^ 2 + b ^ 2) - r) / b

lemma G_nonneg (hb : 0 < b) (r : ℝ) : 0 ≤ G b r :=
  div_nonneg (sub_nonneg.2 (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg b]))) hb.le

lemma measurable_G (b : ℝ) : Measurable (G b) := by unfold G; fun_prop

/-- time of the two-piece slide, up to normalisation -/
lemma G_mul_le (hb : 0 < b) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    G b r * (2 - 2 * √(1 - r)) ≤
      (√(1 - r) * b + (1 - √(1 - r)) * (2 * √(1 + b ^ 2) - 2)) / b * r := by
  set t := √(1 - r) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  have ht1 : t ≤ 1 := by nlinarith
  have hr : r = 1 - t ^ 2 := by linarith
  have h2 := two_piece hb ht0 ht1
  unfold G
  rw [hr, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hb.le
  nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 ht1)]

/-- Jensen's inequality for `G`, as a tangent line -/
lemma G_tangent (hb : 0 < b) (p r : ℝ) :
    1 / √(1 + p ^ 2) ≤ G b r + (1 - p / √(1 + p ^ 2)) / b * r := by
  set S := √(1 + p ^ 2)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS2 : S ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : r * p + b ≤ √(r ^ 2 + b ^ 2) * S := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (r - b * p)])
  have h2 : (r * p + b) / S ≤ √(r ^ 2 + b ^ 2) := by rwa [div_le_iff₀ hS]
  have : G b r + (1 - p / S) / b * r = (√(r ^ 2 + b ^ 2) - r * p / S) / b := by
    unfold G; field_simp; ring
  rw [this, le_div_iff₀ hb]
  have : (r * p + b) / S = r * p / S + 1 / S * b := by field_simp
  linarith

lemma hasDerivAt_two_sqrt {z : ℝ} (hz : 0 < z) : HasDerivAt (fun z => 2 * √z) (1 / √z) z := by
  have h := (Real.hasDerivAt_sqrt hz.ne').const_mul 2
  have e : 2 * (1 / (2 * √z)) = 1 / √z := by
    have := Real.sqrt_pos.2 hz
    field_simp
  rwa [e] at h

/-! ## The two Tonelli steps -/

/-- `k y l x` is the steepness at `x`, if it is smaller than `1 / l`, and otherwise 0 -/
def k (y : ℝ → ℝ) (l x : ℝ) : ℝ≥0∞ := if l * steep y x < 1 then ENNReal.ofReal (steep y x) else 0

lemma measurable_k (y : ℝ → ℝ) : Measurable (Function.uncurry (k y)) := by
  have h : Measurable fun q : ℝ × ℝ => steep y q.2 := (measurable_steep y).comp measurable_snd
  exact Measurable.ite (measurableSet_lt (measurable_fst.mul h) measurable_const)
    h.ennreal_ofReal measurable_const

/-- the height at which the slide becomes flatter than `1 / l` -/
def R (b : ℝ) (y : ℝ → ℝ) (l : ℝ) : ℝ≥0∞ := ∫⁻ x in Ioo 0 b, k y l x

/-- the time spent on the vertical movement below that height -/
def W (b : ℝ) (y : ℝ → ℝ) (l : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo 0 b, k y l x * ENNReal.ofReal (1 / √(1 - y x))

lemma measurable_R (b : ℝ) (y : ℝ → ℝ) : Measurable (R b y) :=
  (measurable_k y).lintegral_prod_right'

namespace IsSlide

lemma lintegral_k (hb : 0 < b) (h : IsSlide b y) {l : ℝ} (hl : 0 < l) (f : ℝ → ℝ≥0∞) :
    ∃ c ∈ Icc 0 b, ∫⁻ x in Ioo 0 b, k y l x * f x
      = ∫⁻ x in Ioo c b, ENNReal.ofReal (steep y x) * f x := by
  obtain ⟨c, hc, hA⟩ := h.flat_part hb hl
  refine ⟨c, hc, ?_⟩
  have hm : MeasurableSet {x | l * steep y x < 1} :=
    measurableSet_lt ((measurable_steep y).const_mul l) measurable_const
  rw [← setLIntegral_congr hA, ← Measure.restrict_restrict hm, ← lintegral_indicator hm]
  refine lintegral_congr fun x => ?_
  by_cases hx : l * steep y x < 1 <;> simp [k, hx, indicator]

/-- `R` and `W` are the height and the time below it -/
lemma R_W (hb : 0 < b) (h : IsSlide b y) {l : ℝ} (hl : 0 < l) :
    ∃ r ∈ Icc (0 : ℝ) 1, R b y l = ENNReal.ofReal r ∧
      W b y l = ENNReal.ofReal (2 - 2 * √(1 - r)) := by
  obtain ⟨c, hc, hA⟩ := h.flat_part hb hl
  have hm : MeasurableSet {x | l * steep y x < 1} :=
    measurableSet_lt ((measurable_steep y).const_mul l) measurable_const
  have key : ∀ f : ℝ → ℝ≥0∞, ∫⁻ x in Ioo 0 b, k y l x * f x
      = ∫⁻ x in Ioo c b, ENNReal.ofReal (steep y x) * f x := by
    intro f
    rw [← setLIntegral_congr hA, ← Measure.restrict_restrict hm, ← lintegral_indicator hm]
    refine lintegral_congr fun x => ?_
    by_cases hx : l * steep y x < 1 <;> simp [k, hx, indicator]
  have hy1 : y c ≤ 1 := (h.le_chord hb hc).trans (by linarith [div_nonneg hc.1 hb.le])
  refine ⟨y c, ⟨h.nonneg c hc, hy1⟩, ?_, ?_⟩
  · have h1 := h.ftc hb (Φ := fun z => z) (φ := fun _ => 1) continuousOn_id
      (fun z _ => hasDerivAt_id z) (fun _ _ => zero_le_one) hc
    have h2 := key fun _ => 1
    simp only [mul_one, one_mul, sub_sub_cancel] at h1 h2
    rw [R, h2, h1]
  · have h1 := h.ftc hb (Φ := fun z => 2 * √z) (φ := fun z => 1 / √z) (by fun_prop)
      (fun z hz => hasDerivAt_two_sqrt hz.1) (fun _ _ => by positivity) hc
    simp only [Real.sqrt_one, mul_one] at h1
    rw [W, key, ← h1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [← ENNReal.ofReal_mul (h.steep_nonneg ⟨hc.1.trans_lt hx.1, hx.2⟩), mul_comm]

lemma lintegral_l {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ l in Ioi (0 : ℝ), (if l * p < 1 then ENNReal.ofReal p else 0) = if p = 0 then 0 else 1 := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have : ∀ l : ℝ, (if l * p < 1 then ENNReal.ofReal p else 0)
      = (Iio (1 / p)).indicator (fun _ => ENNReal.ofReal p) l := by
    intro l; simp only [indicator, mem_Iio, lt_div_iff₀ hp]
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hp.le, if_neg hp.ne']
  simp [hp.ne']

/-- first use of Tonelli: `∫ R` is the length of the part that is not level -/
lemma lintegral_R (h : IsSlide b y) :
    ∫⁻ l in Ioi (0 : ℝ), R b y l = ∫⁻ x in Ioo 0 b, if steep y x = 0 then 0 else 1 := by
  unfold R
  rw [lintegral_lintegral_swap (measurable_k y).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  exact lintegral_l (h.steep_nonneg hx)

lemma lintegral_R_le (h : IsSlide b y) : ∫⁻ l in Ioi (0 : ℝ), R b y l ≤ ENNReal.ofReal b := by
  rw [h.lintegral_R]
  calc _ ≤ ∫⁻ x in Ioo 0 b, 1 := lintegral_mono fun x => by split_ifs <;> simp
    _ = _ := by simp

/-- the bound at one point of the slide -/
lemma pointwise (hb : 0 < b) (h : IsSlide b y) {x : ℝ} (hx : x ∈ Ioo 0 b)
    (hp : steep y x ≠ 0) :
    ENNReal.ofReal (√(1 + steep y x ^ 2) - steep y x) ≤
      ∫⁻ l in Ioi (0 : ℝ), k y l x * ENNReal.ofReal (G b (R b y l).toReal) := by
  have hp : 0 < steep y x := (h.steep_nonneg hx).lt_of_ne' hp
  set p := steep y x with hpdef
  set S := √(1 + p ^ 2) with hS
  have hS2 : S ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hpS : p < S := Real.lt_sqrt_of_sq_lt (by linarith)
  have hq : 0 ≤ (1 - p / S) / b :=
    div_nonneg (sub_nonneg.2 ((div_le_one hS0).2 hpS.le)) hb.le
  set I := ∫⁻ l in Ioo 0 (1 / p), ENNReal.ofReal (G b (R b y l).toReal) with hI
  have e : ∫⁻ l in Ioi (0 : ℝ), k y l x * ENNReal.ofReal (G b (R b y l).toReal)
      = ENNReal.ofReal p * I := by
    have h1 : ∀ l, k y l x * ENNReal.ofReal (G b (R b y l).toReal) = (Iio (1 / p)).indicator
        (fun l => ENNReal.ofReal p * ENNReal.ofReal (G b (R b y l).toReal)) l := by
      intro l; simp only [k, ← hpdef, indicator, mem_Iio, lt_div_iff₀ hp, ite_mul, zero_mul]
    simp_rw [h1]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ENNReal.ofReal (1 / p * (1 / S)) ≤ I + ENNReal.ofReal (1 - p / S) := by
    calc ENNReal.ofReal (1 / p * (1 / S))
        = ∫⁻ l in Ioo 0 (1 / p), ENNReal.ofReal (1 / S) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm (1 / p),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ l in Ioo 0 (1 / p), (ENNReal.ofReal (G b (R b y l).toReal)
            + ENNReal.ofReal ((1 - p / S) / b) * R b y l) := by
          refine setLIntegral_mono' measurableSet_Ioo fun l hl => ?_
          obtain ⟨r, hr, hR, -⟩ := h.R_W hb hl.1
          rw [hR, ENNReal.toReal_ofReal hr.1, ← ENNReal.ofReal_mul hq,
            ← ENNReal.ofReal_add (G_nonneg hb r) (mul_nonneg hq hr.1)]
          exact ENNReal.ofReal_le_ofReal (G_tangent hb p r)
      _ = I + ENNReal.ofReal ((1 - p / S) / b) * ∫⁻ l in Ioo 0 (1 / p), R b y l := by
          rw [lintegral_add_right _ ((measurable_R b y).const_mul _),
            lintegral_const_mul _ (measurable_R b y)]
      _ ≤ I + ENNReal.ofReal ((1 - p / S) / b) * ENNReal.ofReal b := by
          gcongr
          exact (lintegral_mono_set Ioo_subset_Ioi_self).trans h.lintegral_R_le
      _ = _ := by rw [← ENNReal.ofReal_mul hq, div_mul_cancel₀ _ hb.ne']
  rw [e]
  calc ENNReal.ofReal (S - p)
      = ENNReal.ofReal p * ENNReal.ofReal (1 / p * (1 / S) - (1 - p / S)) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        field_simp
        linarith
    _ ≤ ENNReal.ofReal p * I := by
        gcongr
        rw [ENNReal.ofReal_sub _ (sub_nonneg.2 ((div_le_one hS0).2 hpS.le))]
        exact tsub_le_iff_right.2 h2

lemma aemeasurable_inv_sqrt (h : IsSlide b y) :
    AEMeasurable (fun x => ENNReal.ofReal (1 / √(1 - y x))) (volume.restrict (Ioo 0 b)) := by
  have h1 : AEMeasurable y (volume.restrict (Ioo 0 b)) :=
    (h.cont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  exact ((measurable_const.div Real.continuous_sqrt.measurable).comp_aemeasurable
    (h1.const_sub 1)).ennreal_ofReal

/-- second use of Tonelli -/
lemma sloped_part (hb : 0 < b) (h : IsSlide b y) :
    ∫⁻ x in Ioo 0 b, (if steep y x = 0 then 0 else
        ENNReal.ofReal ((√(1 + steep y x ^ 2) - steep y x) * (1 / √(1 - y x))))
      ≤ ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (G b (R b y l).toReal) * W b y l := by
  have hG : Measurable fun l => ENNReal.ofReal (G b (R b y l).toReal) :=
    ((measurable_G b).comp (measurable_R b y).ennreal_toReal).ennreal_ofReal
  calc _ ≤ ∫⁻ x in Ioo 0 b, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (G b (R b y l).toReal) *
        (k y l x * ENNReal.ofReal (1 / √(1 - y x))) := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
        split_ifs with h0
        · exact zero_le
        rw [ENNReal.ofReal_mul (sub_nonneg.2 (Real.le_sqrt_of_sq_le (by linarith)))]
        refine (mul_le_mul_left (h.pointwise hb hx h0) _).trans_eq ?_
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun l => by ring
    _ = _ := by
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun l => ?_
          rw [W, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        · refine (hG.comp measurable_snd).aemeasurable.mul (AEMeasurable.mul ?_ ?_)
          · exact ((measurable_k y).comp measurable_swap).aemeasurable
          · exact h.aemeasurable_inv_sqrt.comp_fst

/-- the time as an integral with values in `[0, ∞]`, with the right derivative -/
def _root_.ConvexSlide.ltime (b : ℝ) (y : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo 0 b, ENNReal.ofReal (√(1 + steep y x ^ 2) / √(1 - y x))

lemma ltime_le (hb : 0 < b) (h : IsSlide b y) :
    ltime b y ≤ 2 + (∫⁻ x in Ioo 0 b, if steep y x = 0 then 1 else 0) +
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (G b (R b y l).toReal) * W b y l := by
  have h1 := h.ftc hb (Φ := fun z => 2 * √z) (φ := fun z => 1 / √z) (by fun_prop)
      (fun z hz => hasDerivAt_two_sqrt hz.1) (fun _ _ => by positivity) (left_mem_Icc.2 hb.le)
  simp only [Real.sqrt_one, h.top, sub_self, Real.sqrt_zero, mul_zero, sub_zero, mul_one,
    ENNReal.ofReal_ofNat] at h1
  have hms : MeasurableSet {x | steep y x = 0} := measurable_steep y (measurableSet_singleton 0)
  have hS := h.aemeasurable_inv_sqrt
  calc ltime b y = ∫⁻ x in Ioo 0 b, ((ENNReal.ofReal (1 / √(1 - y x) * steep y x) +
        (if steep y x = 0 then 1 else 0)) + (if steep y x = 0 then 0 else
        ENNReal.ofReal ((√(1 + steep y x ^ 2) - steep y x) * (1 / √(1 - y x))))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        by_cases h0 : steep y x = 0
        · simp [h0, h.eq_zero_of_steep hx h0]
        · simp only [h0, if_false, add_zero]
          rw [← ENNReal.ofReal_add]
          · congr 1; ring
          · exact mul_nonneg (by positivity) (h.steep_nonneg hx)
          · exact mul_nonneg (sub_nonneg.2 (Real.le_sqrt_of_sq_le (by linarith))) (by positivity)
    _ = (∫⁻ x in Ioo 0 b, (ENNReal.ofReal (1 / √(1 - y x) * steep y x) +
        (if steep y x = 0 then 1 else 0))) + _ := by
        refine lintegral_add_left' (AEMeasurable.add ?_ ?_) _
        · refine (hS.mul (measurable_steep y).ennreal_ofReal.aemeasurable).congr ?_
          exact Eventually.of_forall fun x => (ENNReal.ofReal_mul (by positivity)).symm
        · exact (Measurable.ite hms measurable_const measurable_const).aemeasurable
    _ = (∫⁻ x in Ioo 0 b, ENNReal.ofReal (1 / √(1 - y x) * steep y x)) +
        (∫⁻ x in Ioo 0 b, if steep y x = 0 then 1 else 0) + _ := by
        rw [lintegral_add_right _ (Measurable.ite hms measurable_const measurable_const)]
    _ ≤ _ := by
        rw [h1]
        exact add_le_add_right (h.sloped_part hb) _

end IsSlide

/-! ## The bounds -/

namespace IsSlide

lemma level_add_sloped (b : ℝ) (y : ℝ → ℝ) :
    (∫⁻ x in Ioo 0 b, if steep y x = 0 then 1 else 0) +
      (∫⁻ x in Ioo 0 b, if steep y x = 0 then 0 else 1) = ENNReal.ofReal b := by
  have hms : MeasurableSet {x | steep y x = 0} := measurable_steep y (measurableSet_singleton 0)
  rw [← lintegral_add_left (Measurable.ite hms measurable_const measurable_const)]
  calc _ = ∫⁻ x in Ioo 0 b, 1 := lintegral_congr fun x => by split_ifs <;> simp
    _ = _ := by simp

lemma GW_le (hb : 0 < b) (h : IsSlide b y) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (G b (R b y l).toReal) * W b y l ≤
      ENNReal.ofReal ((max (2 * √(1 + b ^ 2)) (2 + b) - 2) / b) * R b y l := by
  obtain ⟨r, hr, hR, hW⟩ := h.R_W hb hl
  have hM : 0 ≤ max (2 * √(1 + b ^ 2)) (2 + b) - 2 := by
    linarith [le_max_right (2 * √(1 + b ^ 2)) (2 + b)]
  rw [hW, hR, ENNReal.toReal_ofReal hr.1, ← ENNReal.ofReal_mul (G_nonneg hb r),
    ← ENNReal.ofReal_mul (div_nonneg hM hb.le)]
  refine ENNReal.ofReal_le_ofReal ((G_mul_le hb hr.1 hr.2).trans ?_)
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hb.le) hr.1
  have h1 : √(1 - r) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hr.1])
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (2 * √(1 + b ^ 2)) (2 + b))
    (Real.sqrt_nonneg (1 - r))
  have h3 := mul_le_mul_of_nonneg_left (le_max_left (2 * √(1 + b ^ 2)) (2 + b))
    (sub_nonneg.2 h1)
  linarith

lemma GW_lt (hb : 0 < b) (hb' : b < 4 / 3) (h : IsSlide b y) {l : ℝ} (hl : 0 < l)
    (h0 : R b y l ≠ 0) :
    ENNReal.ofReal (G b (R b y l).toReal) * W b y l < R b y l := by
  obtain ⟨r, hr, hR, hW⟩ := h.R_W hb hl
  have hr0 : 0 < r := by
    refine hr.1.lt_of_ne' fun h1 => h0 ?_
    rw [hR, h1, ENNReal.ofReal_zero]
  rw [hW, hR, ENNReal.toReal_ofReal hr.1, ← ENNReal.ofReal_mul (G_nonneg hb r)]
  refine (ENNReal.ofReal_lt_ofReal_iff hr0).2 ((G_mul_le hb hr.1 hr.2).trans_lt ?_)
  have h1 : √(1 - r) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have h2 : 2 * √(1 + b ^ 2) < 2 + b := by
    have : √(1 + b ^ 2) < 1 + b / 2 := (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
    linarith
  have h3 : (√(1 - r) * b + (1 - √(1 - r)) * (2 * √(1 + b ^ 2) - 2)) / b < 1 := by
    rw [div_lt_one hb]
    nlinarith [mul_lt_mul_of_pos_left h2 (sub_pos.2 h1)]
  nlinarith

/-- The upper bound, with values in `[0, ∞]`. -/
lemma ltime_le_max (hb : 0 < b) (h : IsSlide b y) :
    ltime b y ≤ ENNReal.ofReal (max (2 * √(1 + b ^ 2)) (2 + b)) := by
  set M := max (2 * √(1 + b ^ 2)) (2 + b) with hMdef
  have hM : 2 + b ≤ M := le_max_right _ _
  have hq : 1 ≤ (M - 2) / b := by rw [le_div_iff₀ hb]; linarith
  set Z := ∫⁻ x in Ioo 0 b, if steep y x = 0 then (1 : ℝ≥0∞) else 0
  set P := ∫⁻ x in Ioo 0 b, if steep y x = 0 then (0 : ℝ≥0∞) else 1 with hP
  have hZP : Z + P = ENNReal.ofReal b := level_add_sloped b y
  calc ltime b y ≤ 2 + Z + ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal ((M - 2) / b) * R b y l :=
        (h.ltime_le hb).trans <| add_le_add_right
          (setLIntegral_mono' measurableSet_Ioi fun l hl => h.GW_le hb hl) _
    _ = 2 + Z + ENNReal.ofReal ((M - 2) / b) * P := by
        rw [lintegral_const_mul _ (measurable_R b y), h.lintegral_R]
    _ ≤ 2 + ENNReal.ofReal ((M - 2) / b) * Z + ENNReal.ofReal ((M - 2) / b) * P := by
        gcongr
        exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hq)
    _ = 2 + ENNReal.ofReal ((M - 2) / b) * ENNReal.ofReal b := by rw [← hZP]; ring
    _ = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_mul (by linarith), div_mul_cancel₀ _ hb.ne',
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
        congr 1; ring

/-- For `b < 4/3` the bound `2 + b` is not reached. -/
lemma ltime_lt (hb : 0 < b) (hb' : b < 4 / 3) (h : IsSlide b y) :
    ltime b y < ENNReal.ofReal (2 + b) := by
  set Z := ∫⁻ x in Ioo 0 b, if steep y x = 0 then (1 : ℝ≥0∞) else 0 with hZ
  set P := ∫⁻ x in Ioo 0 b, if steep y x = 0 then (0 : ℝ≥0∞) else 1 with hP
  have hZP : Z + P = ENNReal.ofReal b := level_add_sloped b y
  have hZt : Z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hZP ▸ le_self_add)
  have hle : ∀ l ∈ Ioi (0 : ℝ), ENNReal.ofReal (G b (R b y l).toReal) * W b y l ≤ R b y l := by
    intro l hl
    by_cases h0 : R b y l = 0
    · obtain ⟨r, hr, hR, hW⟩ := h.R_W hb hl
      have : r = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 (hR ▸ h0)) hr.1
      simp [hW, this]
    · exact (h.GW_lt hb hb' hl h0).le
  have hfin : ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (G b (R b y l).toReal) * W b y l ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((setLIntegral_mono' measurableSet_Ioi hle).trans h.lintegral_R_le)
  have hlt : ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (G b (R b y l).toReal) * W b y l < P := by
    rw [hP, ← h.lintegral_R]
    refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (s := {l | R b y l ≠ 0})
      (measurable_R b y).aemeasurable hfin
      ((ae_restrict_mem measurableSet_Ioi).mono hle) ?_
      ((ae_restrict_mem measurableSet_Ioi).mono fun l hl h0 => h.GW_lt hb hb' hl h0)
    intro h0
    -- otherwise the slide is level almost everywhere
    have h1 : ∫⁻ l in Ioi (0 : ℝ), R b y l = 0 :=
      (lintegral_eq_zero_iff (measurable_R b y)).2 (by
        rw [Filter.EventuallyEq, ae_iff]; exact h0)
    rw [h.lintegral_R] at h1
    have hms : MeasurableSet {x | steep y x = 0} := measurable_steep y (measurableSet_singleton 0)
    have h2 := (lintegral_eq_zero_iff
      (Measurable.ite hms measurable_const measurable_const)).1 h1
    have h3 := h.ftc hb (Φ := fun z => z) (φ := fun _ => 1) continuousOn_id
      (fun z _ => hasDerivAt_id z) (fun _ _ => zero_le_one) (left_mem_Icc.2 hb.le)
    have h4 : ∫⁻ x in Ioo 0 b, ENNReal.ofReal (1 * steep y x) = ∫⁻ x in Ioo 0 b, 0 := by
      refine lintegral_congr_ae (h2.mono fun x hx => ?_)
      by_cases h5 : steep y x = 0
      · simp [h5]
      · simp [h5] at hx
    rw [h4, h.top] at h3
    simp at h3
  calc ltime b y ≤ 2 + Z + _ := h.ltime_le hb
    _ < 2 + Z + P := ENNReal.add_lt_add_left (ENNReal.add_ne_top.2 ⟨by simp, hZt⟩) hlt
    _ = ENNReal.ofReal (2 + b) := by
        rw [add_assoc, hZP, ENNReal.ofReal_add (by norm_num) hb.le, ENNReal.ofReal_ofNat]

/-- a slide never goes up -/
lemma antitoneOn (h : IsSlide b y) : AntitoneOn y (Icc 0 b) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  have hub : 0 < b - u := by linarith [hv.2]
  have h1 := h.convex.2 hu (right_mem_Icc.2 (hu.1.trans hu.2))
    (show 0 ≤ (b - v) / (b - u) from div_nonneg (sub_nonneg.2 hv.2) hub.le)
    (show 0 ≤ (v - u) / (b - u) from div_nonneg (sub_nonneg.2 huv.le) hub.le)
    (by field_simp; ring)
  have h2 : ((b - v) / (b - u)) • u + ((v - u) / (b - u)) • b = v := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [h2, h.bottom, smul_zero, add_zero, smul_eq_mul] at h1
  refine h1.trans (mul_le_of_le_one_left (h.nonneg u hu) ?_)
  rw [div_le_one hub]; linarith

/-- almost everywhere the slide has a derivative -/
lemma ae_deriv (h : IsSlide b y) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 b), deriv y x = -steep y x := by
  have h1 : MonotoneOn (fun x => -y x) (Icc 0 b) := fun u hu v hv huv => neg_le_neg (h.antitoneOn hu hv huv)
  have h2 := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    ((ae_restrict_iff' measurableSet_Icc).2 h1.ae_differentiableWithinAt_of_mem)
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with x hx hx0
  have h3 : DifferentiableAt ℝ (fun x => -y x) x := hx.differentiableAt (Icc_mem_nhds hx0.1 hx0.2)
  have h4 : DifferentiableAt ℝ y x := by simpa using h3.neg
  exact (uniqueDiffWithinAt_Ioi x).eq_deriv _ (h4.hasDerivAt.hasDerivWithinAt (s := Ioi x))
    (h.hasDeriv hx0)

end IsSlide

/-! ## From `ltime` to `time` -/

namespace IsSlide

lemma time_aux (hb : 0 < b) (h : IsSlide b y) :
    IntervalIntegrable (fun x => √(1 + deriv y x ^ 2) / √(1 - y x)) volume 0 b ∧
      ENNReal.ofReal (time b y) = ltime b y := by
  have h1 : AEMeasurable y (volume.restrict (Ioo 0 b)) :=
    (h.cont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hm : AEStronglyMeasurable (fun x => √(1 + steep y x ^ 2) / √(1 - y x))
      (volume.restrict (Ioo 0 b)) := by
    refine AEMeasurable.aestronglyMeasurable (AEMeasurable.div ?_ ?_)
    · exact (Real.continuous_sqrt.measurable.comp
        (measurable_const.add ((measurable_steep y).pow_const 2))).aemeasurable
    · exact Real.continuous_sqrt.measurable.comp_aemeasurable (h1.const_sub 1)
  have h0 : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] fun x => √(1 + steep y x ^ 2) / √(1 - y x) :=
    Eventually.of_forall fun x => by positivity
  have hi : IntegrableOn (fun x => √(1 + steep y x ^ 2) / √(1 - y x)) (Ioo 0 b) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0]
    exact (h.ltime_le_max hb).trans_lt ENNReal.ofReal_lt_top
  have he : (fun x => √(1 + deriv y x ^ 2) / √(1 - y x)) =ᵐ[volume.restrict (Ioo 0 b)]
      fun x => √(1 + steep y x ^ 2) / √(1 - y x) := by
    filter_upwards [h.ae_deriv] with x hx
    rw [hx, neg_sq]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
    exact hi.congr he.symm
  · rw [time, intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae he, ofReal_integral_eq_lintegral_ofReal hi h0, ltime]

lemma ofReal_time (hb : 0 < b) (h : IsSlide b y) : ENNReal.ofReal (time b y) = ltime b y :=
  (h.time_aux hb).2

/-! ## The lower bound -/

/-- the integrand of the lower bound -/
def _root_.ConvexSlide.φ (c z : ℝ) : ℝ := √(1 - c * z) / √z

lemma _root_.ConvexSlide.φ_integrable (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (φ c) volume 0 t := by
  have h1 : IntervalIntegrable (fun z : ℝ => z ^ (-(1 / 2) : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := h1.continuousOn_mul (g := fun z => √(1 - c * z)) (by fun_prop)
  refine h2.congr fun z hz => ?_
  rw [uIoc_of_le ht] at hz
  simp only [φ]
  rw [Real.rpow_neg hz.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

lemma _root_.ConvexSlide.φ_primitive (c : ℝ) :
    ContinuousOn (fun t => ∫ z in (0 : ℝ)..t, φ c z) (Icc 0 1) ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun t => ∫ z in (0 : ℝ)..t, φ c z) (φ c t) t := by
  constructor
  · have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := φ c)
      (a := 0) (b := 1) (by
        rw [uIcc_of_le zero_le_one]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
          (φ_integrable c zero_le_one))
    rwa [uIcc_of_le zero_le_one] at this
  · intro t ht
    have hc : ContinuousOn (φ c) (Ioi 0) := by
      unfold φ
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (Real.sqrt_pos.2 hz).ne'
    exact intervalIntegral.integral_hasDerivAt_right (φ_integrable c ht.1.le)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht.1) (hc.continuousAt (Ioi_mem_nhds ht.1))

/-- Cauchy's inequality at one point -/
lemma _root_.ConvexSlide.cauchy {c h p : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hch : c * h ≤ 1) :
    √c + φ c h * p ≤ √(1 + p ^ 2) / √h := by
  have hs := Real.sqrt_pos.2 hh
  rw [le_div_iff₀ hs, φ]
  have e : (√c + √(1 - c * h) / √h * p) * √h = √(c * h) + √(1 - c * h) * p := by
    rw [Real.sqrt_mul hc]; field_simp
  rw [e]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := Real.sq_sqrt (mul_nonneg hc hh.le)
  have h2 := Real.sq_sqrt (sub_nonneg.2 hch)
  nlinarith [sq_nonneg (√(c * h) * p - √(1 - c * h))]

/-- the case of equality -/
lemma _root_.ConvexSlide.cauchy_eq {c h p : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hch : c * h ≤ 1)
    (hp : 0 ≤ p) :
    √c + φ c h * p = √(1 + p ^ 2) / √h ↔ c * h * (1 + p ^ 2) = 1 := by
  have hs := Real.sqrt_pos.2 hh
  rw [eq_div_iff hs.ne', φ]
  have e : (√c + √(1 - c * h) / √h * p) * √h = √(c * h) + √(1 - c * h) * p := by
    rw [Real.sqrt_mul hc]; field_simp
  have h1 := Real.sq_sqrt (mul_nonneg hc hh.le)
  have h2 := Real.sq_sqrt (sub_nonneg.2 hch)
  have h3 := Real.sqrt_nonneg (c * h)
  have h4 := Real.sqrt_nonneg (1 - c * h)
  have h5 := Real.sq_sqrt (show 0 ≤ 1 + p ^ 2 by positivity)
  have h6 := Real.sqrt_nonneg (1 + p ^ 2)
  set u := √(c * h)
  set v := √(1 - c * h)
  set S := √(1 + p ^ 2)
  have h7 : (u + v * p) ^ 2 + (u * p - v) ^ 2 = S ^ 2 := by
    rw [h5]; linear_combination (1 + p ^ 2) * h1 + (1 + p ^ 2) * h2
  have h8 : 0 ≤ u + v * p := by positivity
  rw [e]
  constructor
  · intro h9
    rw [h9] at h7
    have h10 : u * p - v = 0 := by nlinarith [sq_nonneg (u * p - v)]
    have h11 : (u * p) ^ 2 = v ^ 2 := by rw [sub_eq_zero.1 h10]
    rw [mul_pow, h1, h2] at h11
    linarith
  · intro h9
    have h11 : (u * p) ^ 2 = v ^ 2 := by rw [mul_pow, h1, h2]; linarith
    have h12 : u * p = v := (sq_eq_sq₀ (by positivity) h4).1 h11
    refine (sq_eq_sq₀ h8 h6).1 ?_
    rw [← h7, h12]; ring

lemma lower_eq (hb : 0 < b) (h : IsSlide b y) {c : ℝ} :
    ∫⁻ x in Ioo 0 b, ENNReal.ofReal (√c + φ c (1 - y x) * steep y x) =
      ENNReal.ofReal (√c * b + ∫ z in (0 : ℝ)..1, φ c z) := by
  have hφ : ∀ z, 0 ≤ φ c z := fun z => by unfold φ; positivity
  have h1 := h.ftc hb (φ_primitive c).1 (φ_primitive c).2 (fun z _ => hφ z) (left_mem_Icc.2 hb.le)
  rw [h.top, sub_self, intervalIntegral.integral_same, sub_zero] at h1
  rw [ENNReal.ofReal_add (by positivity) (intervalIntegral.integral_nonneg zero_le_one
    fun z _ => hφ z), ← h1]
  have h2 : ∫⁻ x in Ioo 0 b, ENNReal.ofReal √c = ENNReal.ofReal (√c * b) := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by positivity)]
  rw [← h2, ← lintegral_add_left measurable_const]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  exact ENNReal.ofReal_add (by positivity) (mul_nonneg (hφ _) (h.steep_nonneg hx))

lemma depth (hb : 0 < b) (h : IsSlide b y) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    0 < 1 - y x ∧ 1 - y x ≤ 1 :=
  ⟨sub_pos.2 (h.lt_one hb ⟨hx.1, hx.2.le⟩), by linarith [h.nonneg x ⟨hx.1.le, hx.2.le⟩]⟩

lemma lower_ltime (hb : 0 < b) (h : IsSlide b y) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (√c * b + ∫ z in (0 : ℝ)..1, φ c z) ≤ ltime b y := by
  rw [← h.lower_eq hb]
  refine setLIntegral_mono' measurableSet_Ioo fun x hx => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨h1, h2⟩ := h.depth hb hx
  exact cauchy hc.1 h1 (by nlinarith [hc.1, hc.2])

lemma time_nonneg (hb : 0 < b) (y : ℝ → ℝ) : 0 ≤ time b y :=
  intervalIntegral.integral_nonneg hb.le fun _ _ => by positivity

/-- **Lower bound.** One inequality for each `c` between 0 and 1. -/
theorem lower (hb : 0 < b) (h : IsSlide b y) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    √c * b + ∫ z in (0 : ℝ)..1, φ c z ≤ time b y := by
  have := h.lower_ltime hb hc
  rw [← h.ofReal_time hb] at this
  exact (ENNReal.ofReal_le_ofReal_iff (time_nonneg hb y)).1 this

/-- A slide with `c h (1 + p ^ 2) = 1` everywhere reaches the lower bound. -/
theorem lower_attained (hb : 0 < b) (h : IsSlide b y) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (he : ∀ x ∈ Ioo 0 b, c * (1 - y x) * (1 + steep y x ^ 2) = 1) :
    time b y = √c * b + ∫ z in (0 : ℝ)..1, φ c z := by
  have h1 : ltime b y = ENNReal.ofReal (√c * b + ∫ z in (0 : ℝ)..1, φ c z) := by
    rw [← h.lower_eq hb]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    obtain ⟨h1, h2⟩ := h.depth hb hx
    exact congrArg _ ((cauchy_eq hc.1 h1 (by nlinarith [hc.1, hc.2]) (h.steep_nonneg hx)).2
      (he x hx)).symm
  rw [← h.ofReal_time hb] at h1
  refine le_antisymm ?_ (h.lower hb hc)
  have h0 : 0 ≤ √c * b + ∫ z in (0 : ℝ)..1, φ c z := add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg zero_le_one fun z _ => by unfold φ; positivity)
  exact (ENNReal.ofReal_le_ofReal_iff h0).1 h1.le

/-- Equality in the lower bound gives `c h (1 + p ^ 2) = 1` almost everywhere. -/
lemma ae_of_eq (hb : 0 < b) (h : IsSlide b y) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (he : time b y ≤ √c * b + ∫ z in (0 : ℝ)..1, φ c z) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 b), c * (1 - y x) * (1 + steep y x ^ 2) = 1 := by
  have h1 : AEMeasurable y (volume.restrict (Ioo 0 b)) :=
    (h.cont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hle : ltime b y ≤ ENNReal.ofReal (√c * b + ∫ z in (0 : ℝ)..1, φ c z) := by
    rw [← h.ofReal_time hb]; exact ENNReal.ofReal_le_ofReal he
  rw [← h.lower_eq hb] at hle
  have hm : AEMeasurable (fun x => ENNReal.ofReal (√(1 + steep y x ^ 2) / √(1 - y x)))
      (volume.restrict (Ioo 0 b)) := by
    refine (AEMeasurable.div ?_ ?_).ennreal_ofReal
    · exact (Real.continuous_sqrt.measurable.comp
        (measurable_const.add ((measurable_steep y).pow_const 2))).aemeasurable
    · exact Real.continuous_sqrt.measurable.comp_aemeasurable (h1.const_sub 1)
  have h2 := ae_eq_of_ae_le_of_lintegral_le
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ENNReal.ofReal_le_ofReal
      (cauchy (p := steep y x) hc.1 (h.depth hb hx).1
        (by nlinarith [hc.1, hc.2, (h.depth hb hx).1, (h.depth hb hx).2])))
    (by rw [h.lower_eq hb]; exact ENNReal.ofReal_ne_top) hm hle
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with x hx hx0
  obtain ⟨h3, h4⟩ := h.depth hb hx0
  have h5 := h.steep_nonneg hx0
  refine (cauchy_eq hc.1 h3 (by nlinarith [hc.1, hc.2]) h5).1 ?_
  exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg (by positivity)
    (mul_nonneg (by unfold φ; positivity) h5)) (by positivity)).1 hx

/-- **Upper bound.** -/
theorem time_le (hb : 0 < b) (h : IsSlide b y) :
    time b y ≤ max (2 * √(1 + b ^ 2)) (2 + b) := by
  have := h.ltime_le_max hb
  rw [← h.ofReal_time hb] at this
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-- **The upper bound for `b < 4/3` is not reached.** -/
theorem time_lt (hb : 0 < b) (hb' : b < 4 / 3) (h : IsSlide b y) : time b y < 2 + b := by
  have := h.ltime_lt hb hb'
  rw [← h.ofReal_time hb] at this
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 this

end IsSlide

/-! ## The chord and the steep slides: the upper bound is sharp -/

/-- all times of slides with base `b` -/
def times (b : ℝ) : Set ℝ := {T | ∃ y, IsSlide b y ∧ time b y = T}

lemma isSlide_bent {a : ℝ} (ha : 0 < a) (hab : a ≤ b) : IsSlide b fun x => max (1 - x / a) 0 where
  convex := by
    refine ConvexOn.sup ?_ (convexOn_const 0 (convex_Icc 0 b))
    refine ⟨convex_Icc 0 b, fun u _ v _ α β _ _ h1 => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    field_simp
    linear_combination (-a) * h1
  cont := by fun_prop
  top := by simp
  bottom := max_eq_right (by rw [sub_nonpos, one_le_div ha]; exact hab)
  nonneg := fun x _ => le_max_right _ _

lemma steep_bent {a x : ℝ} (ha : 0 < a) (hx : x < a) :
    steep (fun x => max (1 - x / a) 0) x = 1 / a := by
  have h1 : HasDerivAt (fun x : ℝ => max (1 - x / a) 0) (-(1 / a)) x := by
    have h2 : HasDerivAt (fun x : ℝ => 1 - x / a) (-(1 / a)) x :=
      ((hasDerivAt_id x).div_const a).const_sub 1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with z hz
    exact max_eq_left (by rw [sub_nonneg, div_le_one ha]; exact hz.le)
  rw [steep, h1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x), neg_neg]

lemma steep_bent' {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    steep (fun x => max (1 - x / a) 0) x = 0 := by
  have h1 : HasDerivAt (fun x : ℝ => max (1 - x / a) 0) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact max_eq_right (by rw [sub_nonpos, one_le_div ha]; exact (mem_Ioi.1 hz).le)
  rw [steep, h1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x), neg_zero]

/-- Straight down to `(a, 0)`, then level: the time is `2 √(1 + a²) + (b - a)`. For `a = b` this
is the chord. -/
theorem time_bent {a : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    time b (fun x => max (1 - x / a) 0) = 2 * √(1 + a ^ 2) + (b - a) := by
  have hb : 0 < b := ha.trans_le hab
  have h := isSlide_bent ha hab
  set y : ℝ → ℝ := fun x => max (1 - x / a) 0 with hy
  have h1 := h.ftc hb (Φ := fun z => 2 * √z) (φ := fun z => 1 / √z) (by fun_prop)
      (fun z hz => hasDerivAt_two_sqrt hz.1) (fun _ _ => by positivity) (left_mem_Icc.2 hb.le)
  simp only [Real.sqrt_one, h.top, sub_self, Real.sqrt_zero, mul_zero, sub_zero, mul_one,
    ENNReal.ofReal_ofNat] at h1
  have hae : ∀ᵐ x ∂volume.restrict (Ioo 0 b), x ≠ a := ae_restrict_of_ae (by
    simp [ae_iff, measure_singleton])
  have h2 : ltime b y = ∫⁻ x in Ioo 0 b, (ENNReal.ofReal √(1 + a ^ 2) *
      ENNReal.ofReal (1 / √(1 - y x) * steep y x) + (Ioo a b).indicator 1 x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hx0
    rcases lt_or_gt_of_ne hx with hx | hx
    · have hi : x ∉ Ioo a b := fun h => absurd h.1 (not_lt.2 hx.le)
      rw [indicator_of_notMem hi, add_zero, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hy,
        steep_bent ha hx]
      congr 1
      have : √(1 + (1 / a) ^ 2) = √(1 + a ^ 2) * (1 / a) := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        have := Real.mul_self_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
        field_simp
        nlinarith
      rw [this]; ring
    · have hi : x ∈ Ioo a b := ⟨hx, hx0.2⟩
      have hs : steep y x = 0 := steep_bent' ha hx
      have hz : y x = 0 := h.eq_zero_of_steep hx0 hs
      rw [indicator_of_mem hi, hs, hz]; simp
  have h3 : ltime b y = ENNReal.ofReal (2 * √(1 + a ^ 2) + (b - a)) := by
    rw [h2, lintegral_add_right _ (measurable_one.indicator measurableSet_Ioo),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, lintegral_indicator_one measurableSet_Ioo,
      Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_left ha.le), Real.volume_Ioo,
      ENNReal.ofReal_add (by positivity) (sub_nonneg.2 hab), mul_comm 2 √(1 + a ^ 2),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_ofNat]
  rw [← h.ofReal_time hb] at h3
  exact (ENNReal.ofReal_eq_ofReal_iff (IsSlide.time_nonneg hb y)
    (add_nonneg (by positivity) (sub_nonneg.2 hab))).1 h3

/-- **The upper bound is sharp for every `b`.** -/
theorem isLUB_times (hb : 0 < b) : IsLUB (times b) (max (2 * √(1 + b ^ 2)) (2 + b)) := by
  constructor
  · rintro T ⟨y, h, rfl⟩
    exact h.time_le hb
  · intro U hU
    refine max_le ?_ ?_
    · have := hU ⟨_, isSlide_bent hb le_rfl, time_bent hb le_rfl⟩
      simpa using this
    · have h1 : ∀ a ∈ Ioc 0 b, 2 + b - a ≤ U := by
        intro a ha
        have h2 := hU ⟨_, isSlide_bent ha.1 ha.2, time_bent ha.1 ha.2⟩
        have h3 : 1 ≤ √(1 + a ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a])
        linarith
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := h1 (min ε b) ⟨lt_min hε hb, min_le_right _ _⟩
      linarith [min_le_left ε b]

/-- For `b ≥ 4/3` the chord is a slowest slide. -/
theorem isGreatest_chord (hb : 4 / 3 ≤ b) :
    IsGreatest (times b) (time b fun x => 1 - x / b) ∧
      time b (fun x => 1 - x / b) = 2 * √(1 + b ^ 2) := by
  have hb0 : 0 < b := by linarith
  have h1 := isSlide_bent hb0 le_rfl
  have h2 := time_bent hb0 le_rfl
  rw [sub_self, add_zero] at h2
  have e : EqOn (fun x => max (1 - x / b) 0) (fun x => 1 - x / b) (Icc 0 b) := fun x hx =>
    max_eq_left (by rw [sub_nonneg, div_le_one hb0]; exact hx.2)
  have h3 : IsSlide b fun x => 1 - x / b :=
    { convex := h1.convex.congr e
      cont := h1.cont.congr e.symm
      top := by simp
      bottom := by simp [hb0.ne']
      nonneg := fun x hx => sub_nonneg.2 ((div_le_one hb0).2 hx.2) }
  have h4 : time b (fun x => 1 - x / b) = 2 * √(1 + b ^ 2) := by
    rw [← h2, time, time]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx hx0
    rw [uIoc_of_le hb0.le] at hx0
    have hx1 : x < b := lt_of_le_of_ne hx0.2 hx
    have h5 : (fun x => max (1 - x / b) 0) =ᶠ[𝓝 x] fun x => 1 - x / b := by
      filter_upwards [Ioo_mem_nhds hx0.1 hx1] with z hz using e ⟨hz.1.le, hz.2.le⟩
    rw [h5.deriv_eq, h5.eq_of_nhds]
  refine ⟨⟨⟨_, h3, rfl⟩, ?_⟩, h4⟩
  rintro T ⟨y, h, rfl⟩
  rw [h4]
  refine (h.time_le hb0).trans (max_le le_rfl ?_)
  have : 1 + b / 2 ≤ √(1 + b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-! ## The cycloid -/

/-- the value of the integral in the lower bound, for `c = sin² (θ/2)` -/
lemma integral_φ {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi) :
    ∫ z in (0 : ℝ)..1, φ (Real.sin (θ / 2) ^ 2) z
      = Real.cos (θ / 2) + θ / 2 / Real.sin (θ / 2) := by
  set s := Real.sin (θ / 2) with hs
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hc0 : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcs : √(1 - s ^ 2) = Real.cos (θ / 2) := by
    rw [hs, ← Real.cos_sq', Real.sqrt_sq hc0]
  have hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun z => (s * √z * √(1 - (s * √z) ^ 2) + Real.arcsin (s * √z)) / s) (φ (s ^ 2) z) z := by
    intro z hz
    have hz0 := Real.sqrt_pos.2 hz.1
    have hz1 : √z < 1 := (Real.sqrt_lt' one_pos).2 (by linarith [hz.2])
    have hu1 : s * √z < 1 := by nlinarith
    have hu0 : 0 < s * √z := by positivity
    have hv : 0 < 1 - (s * √z) ^ 2 := by nlinarith
    have hv' := Real.sqrt_pos.2 hv
    have hv2 := Real.sq_sqrt hv.le
    have e1 : HasDerivAt (fun z => s * √z) (s * (1 / (2 * √z))) z :=
      (Real.hasDerivAt_sqrt hz.1.ne').const_mul s
    have e2 : HasDerivAt (fun u : ℝ => u * √(1 - u ^ 2) + Real.arcsin u)
        (2 * √(1 - (s * √z) ^ 2)) (s * √z) := by
      set u := s * √z
      have f1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_sub 1
      have f2 := ((hasDerivAt_id u).mul (f1.sqrt hv.ne')).add
        (Real.hasDerivAt_arcsin (by linarith) hu1.ne)
      refine f2.congr_deriv ?_
      simp only [id]
      field_simp
      rw [hv2]; ring
    refine ((e2.comp z e1).div_const s).congr_deriv ?_
    rw [φ, mul_pow, Real.sq_sqrt hz.1.le]
    field_simp
  have hcont : ContinuousOn
      (fun z => (s * √z * √(1 - (s * √z) ^ 2) + Real.arcsin (s * √z)) / s) (Icc 0 1) := by
    refine ContinuousOn.div_const (ContinuousOn.add (by fun_prop) ?_) _
    exact (Real.continuous_arcsin.comp (by fun_prop)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd
    (φ_integrable _ zero_le_one)]
  have hasin : Real.arcsin s = θ / 2 := Real.arcsin_sin (by linarith) (by linarith)
  simp [hasin, hcs]
  field_simp

lemma sub_sin_strictMono : StrictMono fun θ : ℝ => θ - Real.sin θ := by
  intro u v huv
  have h1 := Real.sin_sub_sin v u
  have h2 : 0 < (v - u) / 2 := by linarith
  have h3 : |Real.sin ((v - u) / 2)| < (v - u) / 2 :=
    abs_lt.2 ⟨by
      rcases le_or_gt ((v - u) / 2) Real.pi with h5 | h5
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h2.le h5]
      · linarith [Real.neg_one_le_sin ((v - u) / 2), Real.pi_gt_three], Real.sin_lt h2⟩
  have h4 : 2 * Real.sin ((v - u) / 2) * Real.cos ((v + u) / 2) ≤ 2 * |Real.sin ((v - u) / 2)| := by
    have h5 := Real.abs_cos_le_one ((v + u) / 2)
    calc _ ≤ |2 * Real.sin ((v - u) / 2) * Real.cos ((v + u) / 2)| := le_abs_self _
      _ = 2 * |Real.sin ((v - u) / 2)| * |Real.cos ((v + u) / 2)| := by
        rw [abs_mul, abs_mul]; norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h5
  simp only; linarith

lemma sub_sin_surjective : Function.Surjective fun θ : ℝ => θ - Real.sin θ := by
  refine Continuous.surjective (by fun_prop) ?_ ?_
  · refine tendsto_atTop_mono (fun θ => ?_) (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    simp only [id]; linarith [Real.sin_le_one θ]
  · refine tendsto_atBot_mono (fun θ => ?_) (tendsto_atBot_add_const_right _ 1 tendsto_id)
    simp only [id]; linarith [Real.neg_one_le_sin θ]

/-- the angle of the cycloid: `Θ (θ - sin θ) = θ` -/
def Θ : ℝ ≃o ℝ := (sub_sin_strictMono.orderIsoOfSurjective _ sub_sin_surjective).symm

lemma Θ_sub (θ : ℝ) : Θ (θ - Real.sin θ) = θ :=
  sub_sin_strictMono.orderIsoOfSurjective_symm_apply_self _ sub_sin_surjective θ

lemma sub_Θ (w : ℝ) : Θ w - Real.sin (Θ w) = w :=
  sub_sin_strictMono.orderIsoOfSurjective_self_symm_apply _ sub_sin_surjective w

/-- the cycloid with angles from 0 to `θ`, and then the ground: at the horizontal place
`(α - sin α) / (1 - cos θ)` the depth is `(1 - cos α) / (1 - cos θ)` -/
def cycloid (θ x : ℝ) : ℝ := 1 - (1 - Real.cos (min (Θ ((1 - Real.cos θ) * x)) θ)) / (1 - Real.cos θ)

lemma cycloid_deriv {θ x : ℝ} (h0 : 0 < θ) (hπ : θ ≤ Real.pi) (hx : 0 < x)
    (hx' : (1 - Real.cos θ) * x < θ - Real.sin θ ∨ θ = Real.pi) :
    ∃ m ∈ Ioc 0 θ, m = min (Θ ((1 - Real.cos θ) * x)) θ ∧
      HasDerivAt (cycloid θ) (-(Real.sin m / (1 - Real.cos m))) x := by
  have hK : 0 < 1 - Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ h0
    rw [Real.cos_zero] at this; linarith
  set K := 1 - Real.cos θ
  have hΘ0 : 0 < Θ (K * x) := by
    have : Θ 0 < Θ (K * x) := Θ.strictMono (by positivity)
    have h1 := Θ_sub 0
    simp only [Real.sin_zero, sub_zero] at h1
    rwa [h1] at this
  refine ⟨min (Θ (K * x)) θ, ⟨lt_min hΘ0 h0, min_le_right _ _⟩, rfl, ?_⟩
  rcases le_or_gt (Θ (K * x)) θ with hle | hgt
  · -- the cycloid, up to its lowest point
    rw [min_eq_left hle]
    set m := Θ (K * x) with hm
    have hm1 : 0 < 1 - Real.cos m := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hle.trans hπ) hΘ0
      rw [Real.cos_zero] at this; linarith
    have e1 : HasDerivAt Θ (1 - Real.cos m)⁻¹ (K * x) := by
      refine HasDerivAt.of_local_left_inverse (f := fun t => t - Real.sin t)
        Θ.continuous.continuousAt ?_ hm1.ne' (Eventually.of_forall sub_Θ)
      exact (hasDerivAt_id m).sub (Real.hasDerivAt_sin m)
    have e2 : HasDerivAt (fun x => Θ (K * x)) ((1 - Real.cos m)⁻¹ * K) x :=
      HasDerivAt.comp x e1 (by simpa using (hasDerivAt_id x).const_mul K)
    have e3 : HasDerivAt (fun t => Real.cos (min t θ)) (-Real.sin m) m := by
      rcases hle.lt_or_eq with hlt | heq
      · refine (Real.hasDerivAt_cos m).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with t ht using by rw [min_eq_left (le_of_lt ht)]
      · have hθ : θ = Real.pi := by
          rcases hx' with h | h
          · have h2 := Θ.strictMono h
            rw [Θ_sub, ← hm, heq] at h2
            exact absurd h2 (lt_irrefl _)
          · exact h
        have h1 : HasDerivWithinAt (fun t => Real.cos (min t θ)) (-Real.sin m) (Iic m) m := by
          refine (Real.hasDerivAt_cos m).hasDerivWithinAt.congr (fun t ht => ?_) ?_
          · rw [min_eq_left (le_trans ht heq.le)]
          · rw [min_eq_left heq.le]
        have h2 : HasDerivWithinAt (fun t => Real.cos (min t θ)) (-Real.sin m) (Ici m) m := by
          rw [heq, hθ, Real.sin_pi, neg_zero]
          refine (hasDerivWithinAt_const _ _ (Real.cos Real.pi)).congr (fun t ht => ?_) ?_
          · rw [min_eq_right ht]
          · rw [min_self]
        exact (h1.union h2).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    refine (((HasDerivAt.comp x e3 e2).const_sub 1).div_const K |>.const_sub 1).congr_deriv ?_
    field_simp
  · -- the ground
    have hθ : θ = Real.pi := by
      rcases hx' with h | h
      · have h2 := Θ.strictMono h
        rw [Θ_sub] at h2
        exact absurd h2 (not_lt.2 hgt.le)
      · exact h
    rw [min_eq_right hgt.le]
    have h1 : -(Real.sin θ / (1 - Real.cos θ)) = 0 := by rw [hθ, Real.sin_pi]; simp
    rw [h1]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ z in 𝓝 x, θ < Θ (K * z) :=
      (Θ.continuous.comp (continuous_const.mul continuous_id)).continuousAt.eventually_const_lt hgt
    filter_upwards [h2] with z hz
    rw [cycloid, min_eq_right hz.le, div_self hK.ne', sub_self]

/-- the slope of the cycloid is monotone -/
lemma cot_anti {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ Real.pi) :
    Real.sin n / (1 - Real.cos n) ≤ Real.sin m / (1 - Real.cos m) := by
  have hc : ∀ t, 0 < t → t ≤ Real.pi → 0 < 1 - Real.cos t := fun t h0 h1 => by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
    rw [Real.cos_zero] at this; linarith
  rw [div_le_div_iff₀ (hc n (hm.trans_le hmn) hn) (hc m hm (hmn.trans hn))]
  have h1 := Real.sin_sub_sin n m
  have h2 : Real.sin (n - m) = 2 * Real.sin ((n - m) / 2) * Real.cos ((n - m) / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have h3 : Real.cos ((n + m) / 2) ≤ Real.cos ((n - m) / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h4 : 0 ≤ Real.sin ((n - m) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h5 := Real.sin_sub n m
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

theorem isSlide_cycloid {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ Real.pi)
    (hb : b = (θ - Real.sin θ) / (1 - Real.cos θ) ∨
      θ = Real.pi ∧ (θ - Real.sin θ) / (1 - Real.cos θ) ≤ b) :
    IsSlide b (cycloid θ) ∧ ∀ x ∈ Ioo 0 b,
      Real.sin (θ / 2) ^ 2 * (1 - cycloid θ x) * (1 + steep (cycloid θ) x ^ 2) = 1 := by
  have hK : 0 < 1 - Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ h0
    rw [Real.cos_zero] at this; linarith
  have hge : (θ - Real.sin θ) / (1 - Real.cos θ) ≤ b := by
    rcases hb with h | h; exacts [h.ge, h.2]
  have hx' : ∀ x ∈ Ioo 0 b, (1 - Real.cos θ) * x < θ - Real.sin θ ∨ θ = Real.pi := by
    intro x hx
    rcases hb with h | h
    · left; have := hx.2; rwa [h, lt_div_iff₀ hK, mul_comm] at this
    · exact Or.inr h.1
  have hcont : Continuous (cycloid θ) := by
    unfold cycloid
    have := Θ.continuous
    fun_prop
  have hder := fun x (hx : x ∈ Ioo 0 b) => cycloid_deriv h0 hπ hx.1 (hx' x hx)
  have hΘ0 : Θ 0 = 0 := by simpa using Θ_sub 0
  refine ⟨⟨?_, hcont.continuousOn, ?_, ?_, ?_⟩, ?_⟩
  · refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 b) hcont.continuousOn ?_ ?_
    · rw [interior_Icc]
      intro x hx
      obtain ⟨m, -, -, h⟩ := hder x hx
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx z hz hxz
      obtain ⟨m, hm, hm', h⟩ := hder x hx
      obtain ⟨n, hn, hn', h'⟩ := hder z hz
      rw [h.deriv, h'.deriv]
      refine neg_le_neg (cot_anti hm.1 ?_ (hn.2.trans hπ))
      rw [hm', hn']
      exact min_le_min_right _ (Θ.monotone (mul_le_mul_of_nonneg_left hxz hK.le))
  · simp [cycloid, hΘ0, h0.le]
  · have h1 : θ ≤ Θ ((1 - Real.cos θ) * b) := by
      have h2 := Θ.monotone ((div_le_iff₀ hK).1 hge)
      rwa [Θ_sub, mul_comm] at h2
    rw [cycloid, min_eq_right h1, div_self hK.ne', sub_self]
  · intro x hx
    rw [cycloid, sub_nonneg, div_le_one hK]
    have h1 : 0 ≤ Θ ((1 - Real.cos θ) * x) := by
      rw [← hΘ0]; exact Θ.monotone (mul_nonneg hK.le hx.1)
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi (le_min h1 h0.le) hπ (min_le_right _ _)]
  · intro x hx
    obtain ⟨m, hm, hm', h⟩ := hder x hx
    have hm1 : 0 < 1 - Real.cos m := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hm.2.trans hπ) hm.1
      rw [Real.cos_zero] at this; linarith
    rw [steep, h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x), neg_neg, cycloid, ← hm',
      Real.sin_sq_eq_half_sub, sub_sub_cancel, show 2 * (θ / 2) = θ by ring]
    have h2 := Real.sin_sq_add_cos_sq m
    field_simp
    linear_combination h2

/-- **The fastest slide, short base.** The base `b = (θ - sin θ) / (1 - cos θ)` with `0 < θ ≤ π`:
the arc of the cycloid is a fastest slide, and its time is `θ / sin (θ/2)`. -/
theorem isLeast_cycloid {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ Real.pi)
    (hb : b = (θ - Real.sin θ) / (1 - Real.cos θ)) :
    IsLeast (times b) (time b (cycloid θ)) ∧ time b (cycloid θ) = θ / Real.sin (θ / 2) := by
  have hK : 0 < 1 - Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ h0
    rw [Real.cos_zero] at this; linarith
  have hb0 : 0 < b := by rw [hb]; exact div_pos (by linarith [Real.sin_lt h0]) hK
  obtain ⟨h1, h2⟩ := isSlide_cycloid h0 hπ (Or.inl hb)
  have hs0 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : Real.sin (θ / 2) ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, Real.sin_sq_le_one _⟩
  have h3 := h1.lower_attained hb0 hc h2
  refine ⟨⟨⟨_, h1, rfl⟩, ?_⟩, ?_⟩
  · rintro T ⟨y, h, rfl⟩
    rw [h3]; exact h.lower hb0 hc
  · rw [h3, Real.sqrt_sq hs0.le, integral_φ h0 hπ, hb]
    have h4 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have h5 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring]; ring
    rw [h5, h4]
    field_simp
    ring

/-- **The fastest slide, long base.** For `b ≥ π/2` it is half an arch of the cycloid and then the
ground, with the time `b + π/2`. -/
theorem isLeast_level (hb : Real.pi / 2 ≤ b) :
    IsLeast (times b) (time b (cycloid Real.pi)) ∧
      time b (cycloid Real.pi) = b + Real.pi / 2 := by
  have hb0 : 0 < b := by linarith [Real.pi_pos]
  obtain ⟨h1, h2⟩ := isSlide_cycloid (b := b) Real.pi_pos le_rfl (Or.inr ⟨rfl, by
    rw [Real.sin_pi, Real.cos_pi]; norm_num; linarith⟩)
  have hc : Real.sin (Real.pi / 2) ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, Real.sin_sq_le_one _⟩
  have h3 := h1.lower_attained hb0 hc h2
  have h4 : time b (cycloid Real.pi) = b + Real.pi / 2 := by
    rw [h3, integral_φ Real.pi_pos le_rfl]; simp
  refine ⟨⟨⟨_, h1, rfl⟩, ?_⟩, h4⟩
  rintro T ⟨y, h, rfl⟩
  rw [h3]; exact h.lower hb0 hc

/-- every base `b ≤ π/2` belongs to one angle -/
theorem exists_angle (hb : 0 < b) (hb' : b ≤ Real.pi / 2) :
    ∃ θ, 0 < θ ∧ θ ≤ Real.pi ∧ b = (θ - Real.sin θ) / (1 - Real.cos θ) := by
  have hK : ∀ t, 0 < t → t ≤ Real.pi → 0 < 1 - Real.cos t := fun t h0 h1 => by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
    rw [Real.cos_zero] at this; linarith
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  set t := min 1 (b / 2) with ht
  have ht0 : 0 < t := lt_min one_pos (by linarith)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htb : 2 * t ≤ b := by linarith [min_le_right 1 (b / 2)]
  have h1 : (t - Real.sin t) / (1 - Real.cos t) ≤ b := by
    rw [div_le_iff₀ (hK t ht0 (by linarith))]
    have h2 := Real.sin_gt_sub_cube ht0
    have h4 : t ^ 2 / 8 ≤ 1 - Real.cos t := by
      have h3 := Real.sin_gt_sub_cube (half_pos ht0)
      have h6 := Real.sin_sq_eq_half_sub (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h6
      have h7 : t / 4 ≤ Real.sin (t / 2) := by nlinarith [mul_pos ht0 ht0]
      nlinarith
    have h5 : t - Real.sin t ≤ t ^ 3 / 4 := by linarith [pow_pos ht0 3]
    calc t - Real.sin t ≤ 2 * t * (t ^ 2 / 8) := by linarith
      _ ≤ b * (1 - Real.cos t) := by gcongr
  have h2 : ContinuousOn (fun t => (t - Real.sin t) / (1 - Real.cos t)) (Icc t Real.pi) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (hK z (ht0.trans_le hz.1) hz.2).ne'
  have h3 := intermediate_value_Icc (by linarith : t ≤ Real.pi) h2
  obtain ⟨θ, hθ, h4⟩ := h3 ⟨h1, by simp only [Real.sin_pi, Real.cos_pi]; norm_num; exact hb'⟩
  exact ⟨θ, ht0.trans_le hθ.1, hθ.2, h4.symm⟩

/-! ## Slides with two continuous derivatives -/

/-- **For `b > π/2` a slide with two continuous derivatives is slower than the fastest slide.** -/
theorem IsSlide.lt_time_of_contDiffOn (hb : Real.pi / 2 < b) (h : IsSlide b y)
    (h2 : ContDiffOn ℝ 2 y (Ioo 0 b)) : b + Real.pi / 2 < time b y := by
  have hπ := Real.pi_pos
  have hb0 : 0 < b := by linarith
  by_contra hcon
  have hφ : ∫ z in (0 : ℝ)..1, φ 1 z = Real.pi / 2 := by
    have := integral_φ Real.pi_pos le_rfl
    simpa using this
  have hae := h.ae_of_eq hb0 (c := 1) ⟨zero_le_one, le_rfl⟩ (by
    rw [hφ, Real.sqrt_one, one_mul]; exact not_lt.1 hcon)
  have hd1 : ContDiffOn ℝ 1 (deriv y) (Ioo 0 b) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1 h2).2.2
  have hd : ∀ x ∈ Ioo 0 b, HasDerivAt y (deriv y x) x := fun x hx =>
    ((h2.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hdd : ∀ x ∈ Ioo 0 b, HasDerivAt (deriv y) (deriv (deriv y) x) x := fun x hx =>
    ((hd1.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hst : ∀ x ∈ Ioo 0 b, steep y x = -deriv y x := fun x hx => by
    rw [steep, (hd x hx).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)]
  -- the equation of the cycloid holds everywhere
  have heq : EqOn (fun x => (1 - y x) * (1 + deriv y x ^ 2)) (fun _ => 1) (Ioo 0 b) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo ?_ continuousOn_const
    · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hx0
      rw [hst x hx0, neg_sq, one_mul] at hx
      exact hx
    · exact (continuousOn_const.sub (h.cont.mono Ioo_subset_Icc_self)).mul
        (continuousOn_const.add (hd1.continuousOn.pow 2))
  -- where the slide is above the ground, the second derivative is at least 1/2
  have hsec : ∀ x ∈ Ioo 0 b, 0 < y x → 1 / 2 ≤ deriv (deriv y) x := by
    intro x hx hy
    have e1 : HasDerivAt (fun x => (1 - y x) * (1 + deriv y x ^ 2)) 0 x :=
      (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (heq.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2))
    have e2 := ((hd x hx).const_sub 1).mul (((hdd x hx).pow 2).const_add 1)
    have e3 := e1.unique e2
    have e4 := heq hx
    simp only at e4
    obtain ⟨h3, h4⟩ := h.depth hb0 hx
    have hne : deriv y x ≠ 0 := by
      intro h0; rw [h0] at e4; linarith
    set p := deriv y x
    set q := deriv (deriv y) x
    have e5 : p * (2 * (1 - y x) * q - (1 + p ^ 2)) = 0 := by
      simp only [Nat.cast_ofNat, Pi.pow_apply] at e3
      linear_combination -e3
    have e6 : 2 * (1 - y x) * q = 1 + p ^ 2 := by
      linarith [(mul_eq_zero.1 e5).resolve_left hne]
    have hq : 0 ≤ q := by
      by_contra hq
      nlinarith [sq_nonneg p, mul_neg_of_pos_of_neg h3 (not_le.1 hq)]
    nlinarith [sq_nonneg p]
  by_cases hz : ∃ x ∈ Ioo 0 b, y x = 0
  · -- the slide reaches the ground before its end: the second derivative jumps there
    obtain ⟨x₁, hx₁, hy₁⟩ := hz
    set A : Set ℝ := Icc 0 x₁ ∩ y ⁻¹' {0} with hA
    have hsub : Icc 0 x₁ ⊆ Icc 0 b := Icc_subset_Icc_right hx₁.2.le
    have hAc : IsClosed A := (h.cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
    have hAb : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
    have hAm : sInf A ∈ A := hAc.csInf_mem ⟨x₁, ⟨hx₁.1.le, le_rfl⟩, hy₁⟩ hAb
    set x₀ := sInf A
    have hy₀ : y x₀ = 0 := hAm.2
    have hx₀ : x₀ ∈ Ioo 0 b := by
      refine ⟨hAm.1.1.lt_of_ne fun h0 => ?_, hAm.1.2.trans_lt hx₁.2⟩
      rw [← h0, h.top] at hy₀; exact one_ne_zero hy₀
    have hcont : ContinuousAt (deriv (deriv y)) x₀ :=
      (hd1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
        (Ioo_mem_nhds hx₀.1 hx₀.2)
    have hleft : 1 / 2 ≤ deriv (deriv y) x₀ := by
      refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x₀))) ?_
      filter_upwards [Ioo_mem_nhdsLT hx₀.1] with x hx
      have hx' : x ∈ Ioo 0 b := ⟨hx.1, hx.2.trans hx₀.2⟩
      refine hsec x hx' ((h.nonneg x ⟨hx'.1.le, hx'.2.le⟩).lt_of_ne' fun h0 => ?_)
      exact absurd (csInf_le hAb ⟨⟨hx.1.le, hx.2.le.trans hAm.1.2⟩, h0⟩) (not_le.2 hx.2)
    have hzero : ∀ x ∈ Ioo x₀ b, y x = 0 := fun x hx => by
      have hx' : x ∈ Icc 0 b := ⟨(hx₀.1.trans hx.1).le, hx.2.le⟩
      refine le_antisymm ?_ (h.nonneg x hx')
      rw [← hy₀]; exact h.antitoneOn ⟨hx₀.1.le, hx₀.2.le⟩ hx' hx.1.le
    have hright : deriv (deriv y) x₀ ≤ 0 := by
      refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi x₀))) ?_
      filter_upwards [Ioo_mem_nhdsGT hx₀.2] with x hx
      have e1 : ∀ z ∈ Ioo x₀ b, deriv y z = 0 := fun z hz => by
        have : y =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw using hzero w hw
        rw [this.deriv_eq, deriv_const]
      have : deriv y =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with w hw using e1 w hw
      rw [this.deriv_eq, deriv_const]
    linarith
  · -- the slide is a cycloid down to its end, and then the base is `π/2`
    push Not at hz
    set F : ℝ → ℝ := fun z => Real.arcsin √z - √z * √(1 - z) with hF
    have hFd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt F (√z / √(1 - z)) z := by
      intro z hz
      have h0 := Real.sqrt_pos.2 hz.1
      have h1 : √z < 1 := (Real.sqrt_lt' one_pos).2 (by linarith [hz.2])
      have h3 : 0 < 1 - z := by linarith [hz.2]
      have h4 := Real.sqrt_pos.2 h3
      have g1 := Real.hasDerivAt_sqrt hz.1.ne'
      have g2 := ((hasDerivAt_id z).const_sub 1).sqrt h3.ne'
      refine (((Real.hasDerivAt_arcsin (by linarith) h1.ne).comp z g1).sub
        (g1.mul g2)).congr_deriv ?_
      simp only [id]
      rw [Real.sq_sqrt hz.1.le]
      have h5 := Real.sq_sqrt hz.1.le
      have h6 := Real.sq_sqrt h3.le
      field_simp
      rw [h5, h6]; ring
    have hFc : Continuous F := by
      have := Real.continuous_arcsin
      fun_prop
    have hGc : ContinuousOn (fun x => F (1 - y x) - x) (Icc 0 b) :=
      (hFc.comp_continuousOn (continuousOn_const.sub h.cont)).sub continuousOn_id
    have hGd : ∀ x ∈ Ioo 0 b, HasDerivAt (fun x => F (1 - y x) - x) 0 x := by
      intro x hx
      obtain ⟨h3, h4⟩ := h.depth hb0 hx
      have hy : 0 < y x := (h.nonneg x ⟨hx.1.le, hx.2.le⟩).lt_of_ne' (hz x hx)
      have g1 := ((hFd (1 - y x) ⟨h3, by linarith⟩).comp x ((hd x hx).const_sub 1)).sub
        (hasDerivAt_id x)
      refine g1.congr_deriv ?_
      have e4 := heq hx
      simp only at e4
      have hp : 0 ≤ -deriv y x := by rw [← hst x hx]; exact h.steep_nonneg hx
      have e5 : √(1 - y x) * -deriv y x = √(1 - (1 - y x)) := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by linarith) (by positivity)]
        have := Real.mul_self_sqrt h3.le
        linear_combination -(deriv y x) ^ 2 * this - e4
      have h6 : 0 < √(1 - (1 - y x)) := Real.sqrt_pos.2 (by linarith)
      rw [div_mul_eq_mul_div, e5, div_self h6.ne', sub_self]
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope _ _ hb0 hGc hGd
    rw [eq_comm, div_eq_zero_iff] at hc'
    have : F (1 - y b) - b - (F (1 - y 0) - 0) = 0 := hc'.resolve_right (by linarith)
    rw [h.top, h.bottom] at this
    simp [hF] at this
    linarith

/-- **The three statements conjectured by A. G. Ramm.** The first two assumptions on `y` describe the
class of the paper: `y` is a slide with a continuous second derivative inside. For `b ≤ π/2` the
fastest slide is the cycloid with the angle `θ` of `b`, which exists by `exists_angle`. For `b > π/2`
it is half an arch and then the ground. -/
theorem ramm (hb : 0 < b) (h : IsSlide b y) (h2 : ContDiffOn ℝ 2 y (Ioo 0 b)) :
    (b < 4 / 3 → time b y < 2 + b) ∧
    (4 / 3 ≤ b → time b y ≤ time b fun x => 1 - x / b) ∧
    (b ≤ Real.pi / 2 → ∃ θ, 0 < θ ∧ θ ≤ Real.pi ∧ b = (θ - Real.sin θ) / (1 - Real.cos θ) ∧
      time b (cycloid θ) ≤ time b y) ∧
    (Real.pi / 2 < b → time b (cycloid Real.pi) < time b y) := by
  refine ⟨fun h1 => h.time_lt hb h1, fun h1 => (isGreatest_chord h1).1.2 ⟨y, h, rfl⟩, fun h1 => ?_,
    fun h1 => ?_⟩
  · obtain ⟨θ, h3, h4, h5⟩ := exists_angle hb h1
    exact ⟨θ, h3, h4, h5, (isLeast_cycloid h3 h4 h5).1.2 ⟨y, h, rfl⟩⟩
  · rw [(isLeast_level h1.le).2]
    exact h.lt_time_of_contDiffOn h1 h2

end ConvexSlide
#print axioms ConvexSlide.ramm
#print axioms ConvexSlide.IsSlide.time_aux
#print axioms ConvexSlide.IsSlide.time_le
#print axioms ConvexSlide.IsSlide.time_lt
#print axioms ConvexSlide.isLUB_times
#print axioms ConvexSlide.isGreatest_chord
#print axioms ConvexSlide.time_bent
#print axioms ConvexSlide.IsSlide.lower
#print axioms ConvexSlide.isLeast_cycloid
#print axioms ConvexSlide.isLeast_level
#print axioms ConvexSlide.exists_angle
#print axioms ConvexSlide.IsSlide.lt_time_of_contDiffOn
