import Mathlib

/-!
# The signs of the integrals of `(ln t)^j sin t / t`

Source: J.-L. Li, C.-Y. He, F. Qi, *A new determinantal formula and a new recursive relation for
coefficients in the Maclaurin expansion of the reciprocal of the gamma function*, J. Math. Inequal.
20 (2026), no. 3, 967-978, Remark 3, p. 974:

> These values motivate us to conjecture that `(-1)^j I_j > 0`, `j ∈ ℕ₀`.

## The meaning of `I j`
The integral of `(ln t)^j sin t / t` over `(0, ∞)` does not converge absolutely. So Mathlib's integral
over `(0, ∞)` would be `0` by convention, and it is not used. Here `I j` is the limit of the integrals
over `(0, R)` for `R → ∞`. By `intervalIntegrable_integrand` these are ordinary (Lebesgue) integrals,
and by `tendsto_partialIntegral` the limit exists.

## Main statements
* `intervalIntegrable_integrand`, `tendsto_partialIntegral`: `I j` is well defined.
* `bounds`: `j! - j!/(6·3^(j+1)) - 2(j/e)^j ≤ (-1)^j I_j ≤ j! + 2(j/e)^j` for `j ≥ 1`.
* `lower_bound`: `(-1)^j I_j > 0.24 j!` for `j ≥ 1`.
* `sign_conjecture`: `(-1)^j I_j > 0` for every `j ≥ 0`.
-/

open MeasureTheory Set Filter Topology Real intervalIntegral
open scoped Nat

namespace LogSine

/-- The integrand `(ln t)^j * sin t / t`. -/
noncomputable def integrand (j : ℕ) (t : ℝ) : ℝ := log t ^ j * (sin t / t)

/-- The integral over `(0, R)`. -/
noncomputable def partialIntegral (j : ℕ) (R : ℝ) : ℝ := ∫ t in (0 : ℝ)..R, integrand j t

/-- `I j`: the improper integral over `(0, ∞)`, the limit of the integrals over `(0, R)`. -/
noncomputable def I (j : ℕ) : ℝ := limUnder atTop (partialIntegral j)

/-! ### The part on `(0, 1)` -/

lemma image_exp_neg : (fun u : ℝ => exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨exp_pos _, by simpa using hu⟩
  · rintro ⟨h0, h1⟩
    exact ⟨-log t, by simpa using log_neg h0 h1, by simp [exp_log h0]⟩

/-- `∫_0^1 t^n (-ln t)^j dt = j! / (n+1)^(j+1)`. -/
lemma integral_Ioo (n j : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ n * (-log t) ^ j = j ! / ((n : ℝ) + 1) ^ (j + 1) := by
  rw [← image_exp_neg, integral_image_eq_integral_abs_deriv_smul (f' := fun u => -exp (-u))
    measurableSet_Ioi (fun u _ => by
      simpa using ((hasDerivAt_neg u).exp).hasDerivWithinAt)
    (fun a _ b _ h => by simpa using h)]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1) (r := (n : ℝ) + 1)
    (by positivity) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : (1 / ((n : ℝ) + 1)) ^ ((j : ℝ) + 1) * (j ! : ℝ) = j ! / ((n : ℝ) + 1) ^ (j + 1) := by
    rw [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast, one_div, inv_pow]
    ring
  rw [← e, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [smul_eq_mul, abs_neg, abs_of_pos (exp_pos _), log_exp, neg_neg, add_sub_cancel_right,
    rpow_natCast]
  rw [← exp_nat_mul, mul_comm (u ^ j), ← mul_assoc, ← exp_add]
  congr 2
  ring

lemma integrableOn_Ioo (n j : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * (-log t) ^ j) (Ioo 0 1) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioo]
  positivity

lemma integrand_neg (j : ℕ) (t : ℝ) :
    (-1) ^ j * integrand j t = (-log t) ^ j * (sin t / t) := by
  rw [integrand, ← mul_assoc, ← mul_pow]
  simp

lemma measurable_integrand (j : ℕ) : Measurable (integrand j) := by
  unfold integrand
  fun_prop

lemma bounds_unit {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    t ^ 0 * (-log t) ^ j - t ^ 2 * (-log t) ^ j / 6 ≤ (-log t) ^ j * (sin t / t) ∧
    (-log t) ^ j * (sin t / t) ≤ t ^ 0 * (-log t) ^ j ∧ 0 ≤ (-log t) ^ j * (sin t / t) := by
  have hl : 0 ≤ (-log t) ^ j := pow_nonneg (by linarith [log_neg ht.1 ht.2]) j
  have h1 : 1 - t ^ 2 / 6 ≤ sin t / t := by
    rw [le_div_iff₀ ht.1]
    nlinarith [sin_ge_sub_cube ht.1.le]
  have h2 : sin t / t ≤ 1 := by
    rw [div_le_one ht.1]
    exact sin_le ht.1.le
  have h3 : 0 ≤ sin t / t := by nlinarith [ht.1, ht.2]
  refine ⟨?_, ?_, mul_nonneg hl h3⟩ <;> nlinarith [mul_le_mul_of_nonneg_left h1 hl,
    mul_le_mul_of_nonneg_left h2 hl]

lemma integrableOn_unit (j : ℕ) :
    IntegrableOn (fun t : ℝ => (-log t) ^ j * (sin t / t)) (Ioo 0 1) := by
  refine Integrable.mono' (integrableOn_Ioo 0 j) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
  obtain ⟨-, h2, h3⟩ := bounds_unit ht j
  rw [norm_of_nonneg h3]
  exact h2

lemma integrableOn_integrand (j : ℕ) : IntegrableOn (integrand j) (Ioo 0 1) := by
  have h := (integrableOn_unit j).const_mul ((-1) ^ j)
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [← integrand_neg, ← mul_assoc, ← mul_pow]
  simp

/-- The integral over `(0, 1)`, with the sign `(-1)^j`. -/
lemma unit_part (j : ℕ) :
    (j ! : ℝ) - j ! / (6 * 3 ^ (j + 1)) ≤ (-1) ^ j * partialIntegral j 1 ∧
    (-1) ^ j * partialIntegral j 1 ≤ j ! := by
  have e : (-1) ^ j * partialIntegral j 1 = ∫ t in Ioo (0 : ℝ) 1, (-log t) ^ j * (sin t / t) := by
    rw [partialIntegral, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    simp only [integrand_neg]
  have h0 := integral_Ioo 0 j
  have h2 := integral_Ioo 2 j
  rw [e]
  constructor
  · calc (j ! : ℝ) - j ! / (6 * 3 ^ (j + 1))
        = ∫ t in Ioo (0 : ℝ) 1, (t ^ 0 * (-log t) ^ j - t ^ 2 * (-log t) ^ j / 6) := by
          rw [MeasureTheory.integral_sub (integrableOn_Ioo 0 j) ((integrableOn_Ioo 2 j).div_const 6),
            MeasureTheory.integral_div, h0, h2]
          norm_num
          field_simp
      _ ≤ _ := setIntegral_mono_on ((integrableOn_Ioo 0 j).sub ((integrableOn_Ioo 2 j).div_const 6))
          (integrableOn_unit j) measurableSet_Ioo fun t ht => (bounds_unit ht j).1
  · calc _ ≤ ∫ t in Ioo (0 : ℝ) 1, t ^ 0 * (-log t) ^ j :=
          setIntegral_mono_on (integrableOn_unit j) (integrableOn_Ioo 0 j) measurableSet_Ioo
            fun t ht => (bounds_unit ht j).2.1
      _ = _ := by rw [h0]; simp

/-! ### The part on `(1, ∞)` -/

/-- `g(t) = (ln t)^j / t`. -/
noncomputable def g (j : ℕ) (t : ℝ) : ℝ := log t ^ j / t

/-- The derivative of `g`. -/
noncomputable def g' (j : ℕ) (t : ℝ) : ℝ := (j * log t ^ (j - 1) - log t ^ j) / t ^ 2

lemma hasDerivAt_g (j : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (g j) (g' j t) t := by
  have h := ((hasDerivAt_log ht.ne').pow j).div (hasDerivAt_id t) ht.ne'
  refine h.congr_deriv ?_
  simp only [g', id, Pi.pow_apply]
  field_simp

lemma continuousOn_g' (j : ℕ) : ContinuousOn (g' j) (Ioi 0) := by
  intro t ht
  have : t ≠ 0 := (ne_of_gt ht)
  unfold g'
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp_all))

lemma intervalIntegrable_g' (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (g' j) volume a b :=
  ((continuousOn_g' j).mono (by
    rw [uIcc_of_le hab]; exact fun x hx => lt_of_lt_of_le ha hx.1)).intervalIntegrable

lemma intervalIntegrable_g'_cos (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => g' j t * cos t) volume a b :=
  (intervalIntegrable_g' j ha hab).mul_continuousOn continuous_cos.continuousOn

lemma integral_g' (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, g' j t = g j b - g j a :=
  integral_eq_sub_of_hasDerivAt (fun t ht => hasDerivAt_g j (by
    rw [uIcc_of_le hab] at ht; exact lt_of_lt_of_le ha ht.1)) (intervalIntegrable_g' j ha hab)

/-- Integration by parts on `(a, b)`. -/
lemma parts (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, integrand j t = g j a * cos a - g j b * cos b + ∫ t in a..b, g' j t * cos t := by
  have h := integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := g j) (u' := g' j)
    (v := fun t => -cos t) (v' := sin)
    (fun t ht => hasDerivAt_g j (by
      rw [uIcc_of_le hab] at ht; exact lt_of_lt_of_le ha ht.1))
    (fun t _ => by simpa using (hasDerivAt_cos t).fun_neg)
    (intervalIntegrable_g' j ha hab) (continuous_sin.intervalIntegrable _ _)
  have e : ∀ t, integrand j t = g j t * sin t := fun t => by unfold integrand g; ring
  simp only [e, h, mul_neg, intervalIntegral.integral_neg]
  ring

lemma g'_nonneg {j : ℕ} (hj0 : 1 ≤ j) {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ exp j) : 0 ≤ g' j t := by
  have hl : 0 ≤ log t := log_nonneg h1
  have hj : log t ≤ j := (log_le_iff_le_exp (by linarith)).2 h2
  refine div_nonneg ?_ (by positivity)
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  nlinarith [mul_nonneg (pow_nonneg hl n) (sub_nonneg.2 hj)]

lemma g'_nonpos (j : ℕ) {t : ℝ} (h2 : exp j ≤ t) : g' j t ≤ 0 := by
  have ht : 0 < t := lt_of_lt_of_le (exp_pos _) h2
  have hj : (j : ℝ) ≤ log t := (le_log_iff_exp_le ht).2 h2
  have hl : 0 ≤ log t := le_trans (by positivity) hj
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  cases j with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, pow_succ]
    nlinarith [mul_nonneg (pow_nonneg hl n) (sub_nonneg.2 hj)]

lemma abs_mul_cos_le (x t : ℝ) : ‖x * cos t‖ ≤ |x| := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)

lemma abs_integral_le_of_nonneg (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ t ∈ Ioc a b, 0 ≤ g' j t) : |∫ t in a..b, g' j t * cos t| ≤ g j b - g j a := by
  rw [← integral_g' j ha hab, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hab (ae_of_all _ fun t ht => ?_) (intervalIntegrable_g' j ha hab)
  simpa [abs_of_nonneg (h t ht)] using abs_mul_cos_le (g' j t) t

lemma abs_integral_le_of_nonpos (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ t ∈ Ioc a b, g' j t ≤ 0) : |∫ t in a..b, g' j t * cos t| ≤ g j a - g j b := by
  have e : g j a - g j b = ∫ t in a..b, -g' j t := by
    rw [intervalIntegral.integral_neg, integral_g' j ha hab]; ring
  rw [e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (g := fun t => -g' j t) hab (ae_of_all _ fun t ht => ?_)
    (intervalIntegrable_g' j ha hab).neg
  simpa [abs_of_nonpos (h t ht)] using abs_mul_cos_le (g' j t) t

lemma tendsto_g (j : ℕ) : Tendsto (g j) atTop (𝓝 0) := by
  simpa [funext (g.eq_1 j)] using tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero

lemma one_le_exp_nat (j : ℕ) : (1 : ℝ) ≤ exp j := one_le_exp (by positivity)

lemma integrableOn_g'_cos (j : ℕ) : IntegrableOn (fun t => g' j t * cos t) (Ioi 1) := by
  have h1 : IntegrableOn (g' j) (Ioi 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi (one_le_exp_nat j)]
    refine IntegrableOn.union ?_ ?_
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (one_le_exp_nat j)).1
        (intervalIntegrable_g' j one_pos (one_le_exp_nat j))
    · exact integrableOn_Ioi_deriv_of_nonpos'
        (fun t ht => hasDerivAt_g j (lt_of_lt_of_le (exp_pos _) ht))
        (fun t ht => g'_nonpos j (le_of_lt ht)) (tendsto_g j)
  refine Integrable.mono h1 ?_ (ae_of_all _ fun t => abs_mul_cos_le _ _)
  exact h1.aestronglyMeasurable.mul continuous_cos.aestronglyMeasurable

/-- The integrals over `(1, R)` converge. -/
lemma tendsto_tail (j : ℕ) : Tendsto (fun R => ∫ t in (1 : ℝ)..R, integrand j t) atTop
    (𝓝 (g j 1 * cos 1 + ∫ t in Ioi (1 : ℝ), g' j t * cos t)) := by
  have h1 : Tendsto (fun R => g j R * cos R) atTop (𝓝 0) :=
    squeeze_zero_norm (fun R => abs_mul_cos_le _ _) (by simpa using (tendsto_g j).abs)
  have h2 := intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_g'_cos j) tendsto_id
  have h3 := ((tendsto_const_nhds (x := g j 1 * cos 1)).sub h1).add h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  exact (parts j one_pos hR).symm

/-- The integrand is integrable on every interval `(0, R)`. -/
theorem intervalIntegrable_integrand (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (integrand j) volume 0 R := by
  have h1 : IntervalIntegrable (integrand j) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact integrableOn_integrand j
  have h2 : ∀ S : ℝ, 1 ≤ S → IntervalIntegrable (integrand j) volume 1 S := by
    intro S hS
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le hS] at ht
    have : t ≠ 0 := by linarith [ht.1]
    unfold integrand
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp_all))
  refine (h1.trans (h2 (max 1 R) (le_max_left _ _))).mono_set ?_
  rw [uIcc_of_le hR, uIcc_of_le (by positivity)]
  exact Icc_subset_Icc_right (le_max_right _ _)

lemma partialIntegral_eq (j : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    partialIntegral j R = partialIntegral j 1 + ∫ t in (1 : ℝ)..R, integrand j t := by
  have h0 := intervalIntegrable_integrand j zero_le_one
  exact (integral_add_adjacent_intervals h0
    (h0.symm.trans (intervalIntegrable_integrand j (by linarith)))).symm

/-- The improper integral converges, and `I j` is its value. -/
theorem tendsto_partialIntegral (j : ℕ) : Tendsto (partialIntegral j) atTop (𝓝 (I j)) := by
  refine tendsto_nhds_limUnder
    ⟨partialIntegral j 1 + (g j 1 * cos 1 + ∫ t in Ioi (1 : ℝ), g' j t * cos t), ?_⟩
  refine ((tendsto_tail j).const_add _).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  exact (partialIntegral_eq j hR).symm

lemma g_exp (j : ℕ) : g j (exp j) = (j / exp 1) ^ j := by
  rw [g, log_exp, div_pow, ← exp_nat_mul, mul_one]

/-- For `j ≥ 1` the integral over `(1, R)` is at most `2 (j/e)^j` in size. -/
lemma abs_tail_le {j : ℕ} (hj : 1 ≤ j) {R : ℝ} (hR : exp j ≤ R) :
    |∫ t in (1 : ℝ)..R, integrand j t| ≤ 2 * (j / exp 1) ^ j := by
  have h1 := one_le_exp_nat j
  have hR0 : 0 < R := by linarith
  have g1 : g j 1 = 0 := by simp [g, show j ≠ 0 by omega]
  have gR : 0 ≤ g j R := div_nonneg (pow_nonneg (log_nonneg (by linarith)) _) hR0.le
  have a1 := abs_integral_le_of_nonneg j one_pos h1 fun t ht => g'_nonneg hj ht.1.le ht.2
  have a2 := abs_integral_le_of_nonpos j (exp_pos _) hR fun t ht => g'_nonpos j ht.1.le
  have a3 := abs_mul_cos_le (g j R) R
  rw [Real.norm_eq_abs, abs_of_nonneg gR] at a3
  rw [parts j one_pos (h1.trans hR), g1, ← integral_add_adjacent_intervals
    (intervalIntegrable_g'_cos j one_pos h1) (intervalIntegrable_g'_cos j (exp_pos _) hR),
    ← g_exp]
  rw [g1] at a1
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- `e (j/e)^j ≤ j!` for `j ≥ 1`. -/
lemma exp_mul_pow_le_factorial {j : ℕ} (hj : 1 ≤ j) : exp 1 * (j / exp 1) ^ j ≤ j ! := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h := one_add_inv_pow_le_exp (n := n)
    have e : exp 1 * (((n + 1 : ℕ) : ℝ) / exp 1) ^ (n + 1)
        = (n + 1) * ((1 + (n : ℝ)⁻¹) ^ n / exp 1) * (exp 1 * (n / exp 1) ^ n) := by
      have : (((n + 1 : ℕ) : ℝ) / exp 1) = (1 + (n : ℝ)⁻¹) * (n / exp 1) := by
        push_cast; field_simp
      rw [pow_succ, this, mul_pow]
      field_simp
    rw [e, Nat.factorial_succ]
    push_cast
    have h1 : (1 + (n : ℝ)⁻¹) ^ n / exp 1 ≤ 1 := (div_le_one (exp_pos 1)).2 h
    have h2 : ((n : ℝ) + 1) * ((1 + (n : ℝ)⁻¹) ^ n / exp 1) ≤ n + 1 := by nlinarith
    exact mul_le_mul h2 ih (by positivity) (by positivity)

/-! ### The theorems -/

/-- For `j ≥ 1` the number `(-1)^j I_j` is close to `j!`. -/
theorem bounds {j : ℕ} (hj : 1 ≤ j) :
    (j ! : ℝ) - j ! / (6 * 3 ^ (j + 1)) - 2 * (j / exp 1) ^ j ≤ (-1) ^ j * I j ∧
    (-1) ^ j * I j ≤ j ! + 2 * (j / exp 1) ^ j := by
  have hu := unit_part j
  have ht : Tendsto (fun R => (-1) ^ j * partialIntegral j R) atTop (𝓝 ((-1) ^ j * I j)) :=
    (tendsto_partialIntegral j).const_mul _
  have key : ∀ R, exp j ≤ R →
      |(-1) ^ j * ∫ t in (1 : ℝ)..R, integrand j t| ≤ 2 * (j / exp 1) ^ j := fun R hR => by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_tail_le hj hR
  constructor
  · refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (exp j)] with R hR
    rw [partialIntegral_eq j ((one_le_exp_nat j).trans hR), mul_add]
    linarith [(abs_le.1 (key R hR)).1]
  · refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (exp j)] with R hR
    rw [partialIntegral_eq j ((one_le_exp_nat j).trans hR), mul_add]
    linarith [(abs_le.1 (key R hR)).2]

/-- `(-1)^j I_j > 0.24 j!` for `j ≥ 1`. -/
theorem lower_bound {j : ℕ} (hj : 1 ≤ j) : 0.24 * (j ! : ℝ) < (-1) ^ j * I j := by
  have h1 := (bounds hj).1
  have h2 := exp_mul_pow_le_factorial hj
  have hf : (0 : ℝ) < j ! := by positivity
  have h3 : (j ! : ℝ) / (6 * 3 ^ (j + 1)) ≤ j ! / 54 := by
    refine div_le_div_of_nonneg_left hf.le (by norm_num) ?_
    have : (3 : ℝ) ^ 2 ≤ 3 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h4 : 0 ≤ ((j : ℝ) / exp 1) ^ j := by positivity
  have h5 := exp_one_gt_d9
  have h6 : 2.7182818283 * ((j : ℝ) / exp 1) ^ j ≤ j ! := by nlinarith
  norm_num at h6 ⊢
  linarith

/-- The case `j = 0`. (The value is known to be `π/2`; this is not used.) -/
theorem I_zero_pos : 0 < I 0 := by
  have hu := (unit_part 0).1
  have hc : 1 - 1 ^ 2 / 2 ≤ cos 1 := one_sub_sq_div_two_le_cos
  refine lt_of_lt_of_le (b := 0.4) (by norm_num) (ge_of_tendsto (tendsto_partialIntegral 0) ?_)
  have hs : ∀ᶠ R in atTop, g 0 R < 0.01 := (tendsto_g 0).eventually_lt_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hs] with R hR hg
  have gR : 0 ≤ g 0 R := by unfold g; positivity
  have a2 := abs_integral_le_of_nonpos 0 one_pos hR fun t ht => g'_nonpos 0 (by simpa using ht.1.le)
  have a3 := abs_mul_cos_le (g 0 R) R
  rw [Real.norm_eq_abs, abs_of_nonneg gR] at a3
  rw [partialIntegral_eq 0 hR, parts 0 one_pos hR]
  have g1 : g 0 1 = 1 := by simp [g]
  rw [g1] at a2 ⊢
  norm_num at hu hc hg ⊢
  linarith [(abs_le.1 a2).1, (abs_le.1 a3).2]

/-- **The conjecture of Li, He and Qi.** `(-1)^j I_j > 0` for every `j ≥ 0`. -/
theorem sign_conjecture (j : ℕ) : 0 < (-1) ^ j * I j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using I_zero_pos
  · exact lt_trans (by positivity) (lower_bound hj)

end LogSine

#print axioms LogSine.intervalIntegrable_integrand
#print axioms LogSine.tendsto_partialIntegral
#print axioms LogSine.bounds
#print axioms LogSine.lower_bound
#print axioms LogSine.sign_conjecture
