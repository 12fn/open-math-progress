import OMAStatements.S_oeis_a262982
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a192823.lean
/-!
# Prime number theorem

The `kitPNT` section below is reproduced verbatim from the proof by @hoodbroskillson
in Left to Solve pull request 16918. That proof formalizes Newman’s analytic proof
in Zagier’s presentation. This module retains the section and changes the imports.

Source: https://github.com/lefttosolve2/open-math-agents/pull/16918
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
-/

section kitPNT
/-!
# Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`, `tendsto_primeCounting_div`,
  `primeCounting_isEquivalent`, `tendsto_primeCounting_nat`: the PNT.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/-! ## Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

/-! ## Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

/-! ## Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

/-! ## Newman's contour estimate -/

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  -- decomposition
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/-! ## Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

/-! ## Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/-! ## The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

/-- **Prime Number Theorem**: `π(x) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hE : Tendsto (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) *
      (Real.log x / x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => |C| / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Real.norm_eq_abs (Real.log x / x), abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs (x / Real.log x ^ 2), abs_of_pos (by positivity)] at hx
    calc _ ≤ C * (x / Real.log x ^ 2) * (Real.log x / x) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = C / Real.log x := by field_simp
      _ ≤ |C| / Real.log x := div_le_div_of_nonneg_right (le_abs_self C) hl.le
  have := tendsto_theta_div.add hE
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  field_simp
  ring

/-- **Prime Number Theorem**, asymptotic-equivalence form: `π(x) ~ x / log x`. -/
theorem primeCounting_isEquivalent : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x) :=
  isEquivalent_of_tendsto_one tendsto_primeCounting_div

/-- **Prime Number Theorem** for natural numbers: `π(n) / (n / log n) → 1`. -/
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1) := by
  have := tendsto_primeCounting_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp [Function.comp, Nat.floor_natCast]

end pnt

end OMAPNT

end kitPNT
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos694.erdos_694.R1.H2.R1.H2.R1.H2.lean
-- tags: Brun–Titchmarsh, Selberg sieve, primes in short intervals, primes in arithmetic progressions, upper bound sieve, π(x+y)-π(x) ≪ y/log y, Chebyshev upper bound, Selberg G ≥ (φ(q)/q) log z
-- use-when: explicit upper bound for the number of primes in (x, x+y] (≤ 165 y/log y, y ≥ 2), in a progression p ≡ a mod q up to x (≤ 170 x/(φ(q) log(x/q)), q < x), in (X, 2X] (≤ 165 X/log X) or in (x, x+x^θ] (≤ 330 x^θ/(θ log x)); sieve forms with free level z
-- source: own (Selberg sieve + G lower bound); sieve core copied from lemmas/NumberTheory/CoprimeSelbergSieve.lean (abstract Selberg/Rankin from @senamakel's Erdos16 romanoff R1.H1)
section

open scoped Classical
open Finset

namespace HilbertDB.BrunTitchmarsh

variable {ι : Type*} [DecidableEq ι]
/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract
/-! ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

/-- Distinct subsets of a pairwise coprime family of numbers `≥ 2` have distinct products. -/
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have key := selberg_residue N Q hQ hQc C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => hQ p (h₁'.1 (mem_inter.mp hp).1))
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ2 hQc z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

/-! ## Selberg's G ≥ log z for the one-dimensional prime sieve -/

theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hFun
  apply div_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

/-- Truncated geometric series: `Σ_{1 ≤ k < K} p^{-k} ≤ 1/(p-1) = h(p)`. -/
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

/-- For a set `S` of primes, the `m < z` with prime support exactly `S` contribute at most
`Π_{p∈S} 1/(p-1)` to the harmonic sum. -/
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := by
    intro m hm
    simp only [F, mem_filter, mem_Ico] at hm
    exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm
    obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [mem_pi]
    intro p hp
    simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨h0, -, hpf⟩ := hF m hm
    simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) :=
        (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

/-- **Selberg's `G` dominates the harmonic sum** (one-dimensional prime case). If `Q` is a set
of primes containing every prime `< z`, then with `g(p) = 1/p`,
`Σ_{1 ≤ m < z} 1/m ≤ G = Σ_{S ⊆ Q, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := by
    intro m hm
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact hQz p hpp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hm.2)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

/-- `log z ≤ Σ_{1 ≤ m < z} 1/m` for `z ≥ 1`. -/
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
  rw [e]; simpa using h

/-- **`G ≥ log z`** for the one-dimensional prime sieve: `Q` a set of primes containing all
primes `< z`, `g(p) = 1/p`, support `levelFamily Q z`. -/
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
  (log_le_sum_Ico_inv z hz).trans (harmonic_le_selbergG Q hQ z hQz)

/-! ## Removing the primes dividing `q` from `G` -/

theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  set g : ℕ → ℝ := fun p : ℕ => 1 / (p : ℝ)
  set P := q.primeFactors
  set LF := levelFamily ((range z).filter Nat.Prime) z
  set LFq := levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z
  set H : Finset ℕ → ℝ := fun S => ∏ p ∈ S, hFun g p
  have hH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 ≤ H S := fun S hS =>
    prod_nonneg fun p hp => hFun_inv_nonneg (hS p hp).two_le
  set ψ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S ∩ P, S \ P)
  have hinj : Set.InjOn ψ LF := by
    intro S _ T _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S P, ← sdiff_union_inter T P, h.1, h.2]
  have himg : LF.image ψ ⊆ P.powerset ×ˢ LFq := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [LF, levelFamily, mem_filter, mem_powerset] at hS
    simp only [ψ, mem_product, mem_powerset, LFq, levelFamily, mem_filter]
    refine ⟨inter_subset_right, ?_, ?_⟩
    · intro p hp
      rw [mem_sdiff] at hp
      have h1 := hS.1 hp.1
      rw [mem_filter] at h1 ⊢
      exact ⟨h1.1, h1.2, fun hd => hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2, hd, hq⟩)⟩
    · refine lt_of_le_of_lt ?_ hS.2
      exact prod_le_prod_of_subset_of_one_le' sdiff_subset
        fun p hp _ => (mem_filter.mp (hS.1 hp)).2.one_lt.le
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hLFq : ∀ S ∈ LFq, ∀ p ∈ S, p.Prime := fun S hS p hp => by
    simp only [LFq, levelFamily, mem_filter, mem_powerset] at hS
    exact (mem_filter.mp (hS.1 hp)).2.1
  calc selbergG g LF = ∑ S ∈ LF, H (ψ S).1 * H (ψ S).2 := by
        unfold selbergG; refine sum_congr rfl fun S _ => ?_
        simp only [H, ψ]; rw [prod_inter_mul_prod_sdiff]
    _ = ∑ x ∈ LF.image ψ, H x.1 * H x.2 :=
        (sum_image (f := fun x => H x.1 * H x.2) hinj).symm
    _ ≤ ∑ x ∈ P.powerset ×ˢ LFq, H x.1 * H x.2 :=
        sum_le_sum_of_subset_of_nonneg himg fun x hx _ =>
          mul_nonneg (hH _ fun p hp => hPp p (mem_powerset.mp (mem_product.mp hx).1 hp))
            (hH _ (hLFq _ (mem_product.mp hx).2))
    _ = (∑ A ∈ P.powerset, H A) * ∑ B ∈ LFq, H B := by rw [sum_product, sum_mul_sum]
    _ = _ := by rw [prod_one_add]; rfl

/-- `φ(q)/q = Π_{p ∣ q} (1 - 1/p)` and `Π_{p∣q} (1 + h(p)) · φ(q)/q = 1` for `h(p) = 1/(p-1)`. -/
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [h, mul_div_cancel_left₀ _ hq0, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold hFun
  field_simp
  ring

/-- **Selberg's `G` for primes not dividing `q`:** `(φ(q)/q) log z ≤ G_q`, where
`G_q = Σ_{S ⊆ {p < z prime, p ∤ q}, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  have hG := log_le_selbergG ((range z).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) z hz
    (fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩)
  have hsplit := selbergG_le_prod_mul z q hq
  have hone := prod_one_add_hFun_mul_totient q hq
  have hr : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  calc (Nat.totient q : ℝ) / q * Real.log z
      ≤ (Nat.totient q : ℝ) / q * selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter Nat.Prime) z) := mul_le_mul_of_nonneg_left hG hr
    _ ≤ (Nat.totient q : ℝ) / q * ((∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)) :=
        mul_le_mul_of_nonneg_left hsplit hr
    _ = _ := by rw [← mul_assoc, mul_comm ((Nat.totient q : ℝ) / q), hone, one_mul]

/-- **Selberg sieve on `r + q j`.** The number of `j < N` with `r + q j` a prime `≥ z` is at most
`N / G_q + z^4` (no coprimality assumption on `r, q` needed). -/
theorem sifted_count (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4 := by
  set Q := (range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.1.two_le
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hp').2.1).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + q * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := by
    intro ℓ n
    simp only [C]
    have e : r + q * n = (r + q * (n % ℓ)) + ℓ * (q * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omega C ℓ = 1 := by
    intro ℓ hℓ
    have hℓp := (mem_filter.mp hℓ).2.1
    have hcop : Nat.Coprime q ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos hcop hP r
    unfold omega
    simp only [C]
    rw [this]
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hℓp.pos, dvd_zero ℓ⟩
    rw [e, card_singleton]
  have hω0 : ∀ p ∈ Q, 0 < omega C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omega C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue_level N z hz Q hQ2 hQc C hper hω0 hω1
  have hG : selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  refine le_trans ?_ key
  have hsub : (range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
      ⊆ (range N).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2.1
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcR : (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine le_of_le_of_eq hcR ?_
  congr 2
  ext n; simp only [mem_filter]

/-- **Sieve form of Brun–Titchmarsh in progressions.** For `q ≥ 1`, `z ≥ 2` and any `a`,
`#{p ≤ x prime : p ≡ a (mod q)} ≤ z + (⌊x/q⌋ + 1) / ((φ(q)/q) log z) + z^4`. -/
theorem primes_AP_le_sieve (x q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ z + ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) + (z : ℝ) ^ 4 := by
  set A := (range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)
  set B := (range (x / q + 1)).filter
    (fun j => (a % q + q * j).Prime ∧ z ≤ a % q + q * j)
  have hsub : A ⊆ (range z).filter Nat.Prime ∪ B.image (fun j => a % q + q * j) := by
    intro p hp
    simp only [A, mem_filter, mem_range] at hp
    rw [mem_union]
    by_cases hpz : p < z
    · left; exact mem_filter.mpr ⟨mem_range.mpr hpz, hp.2.1⟩
    · right
      refine mem_image.mpr ⟨p / q, ?_, ?_⟩
      · have e : a % q + q * (p / q) = p := by rw [← hp.2.2]; exact Nat.mod_add_div p q
        simp only [B, mem_filter, mem_range, e]
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), hp.2.1, by omega⟩
      · rw [← hp.2.2]; exact Nat.mod_add_div p q
  have hcard : (A.card : ℝ) ≤ z + B.card := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((range z).filter Nat.Prime).card ≤ z := (card_filter_le _ _).trans (card_range z).le
    have h3 := card_image_le (s := B) (f := fun j => a % q + q * j)
    have : A.card ≤ z + B.card := by omega
    exact_mod_cast this
  have hB := sifted_count (a % q) q (x / q + 1) z hq hz
  have hGq := totient_mul_log_le_selbergG z q (by omega) (by omega)
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hpos : 0 < (Nat.totient q : ℝ) / q * Real.log z := by
    have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hdiv : ((x / q + 1 : ℕ) : ℝ) / selbergG (fun p : ℕ => 1 / (p : ℝ))
        (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
      ≤ ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hpos hGq
  linarith

/-! ## Choosing the level `z = ⌈t^{1/5}⌉` -/

theorem level_choice (t : ℝ) (ht : 1 < t) :
    2 ≤ ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧ Real.log t / 5 ≤ Real.log ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧
      (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) + (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) ^ 4 ≤ 160 * t / Real.log t := by
  set u := t ^ (1 / 5 : ℝ) with hu
  have hu1 : 1 < u := Real.one_lt_rpow ht (by norm_num)
  have hu5 : u ^ 5 = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hlogt : Real.log t = 5 * Real.log u := by
    rw [← hu5, Real.log_pow]; norm_num
  have hz2 : 1 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hu1)
  have hzle : (⌈u⌉₊ : ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ u by linarith); linarith
  have hzge : u ≤ ⌈u⌉₊ := Nat.le_ceil u
  refine ⟨hz2, ?_, ?_⟩
  · rw [hlogt]
    have := Real.log_le_log (by linarith) hzge
    linarith
  · have hlpos : 0 < Real.log t := Real.log_pos ht
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hz4 : (⌈u⌉₊ : ℝ) ^ 4 ≤ (2 * u) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hzle 4
    rw [le_div_iff₀ hlpos]
    have hu4 : 1 ≤ u ^ 3 := one_le_pow₀ hu1.le
    have h1 : (⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4 ≤ 32 * u ^ 4 := by nlinarith
    have h2 : Real.log t ≤ 5 * u := by linarith
    have h3 : 0 ≤ (⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4 := by positivity
    calc ((⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4) * Real.log t ≤ (32 * u ^ 4) * (5 * u) :=
          mul_le_mul h1 h2 hlpos.le (by positivity)
      _ = 160 * u ^ 5 := by ring
      _ = 160 * t := by rw [hu5]

/-- **Brun–Titchmarsh in arithmetic progressions.** For `1 ≤ q < x` and any `a`,
`#{p ≤ x prime : p ≡ a (mod q)} ≤ 170 x / (φ(q) log(x/q))`. -/
theorem brun_titchmarsh_AP (x q a : ℕ) (hq : 1 ≤ q) (hqx : q < x) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ 170 * x / (Nat.totient q * Real.log ((x : ℝ) / q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqxR : (q : ℝ) < x := by exact_mod_cast hqx
  set t : ℝ := (x : ℝ) / q with ht
  have ht1 : 1 < t := by rw [ht, lt_div_iff₀ hq0]; linarith
  obtain ⟨hz2, hlz, herr⟩ := level_choice t ht1
  set z := ⌈t ^ (1 / 5 : ℝ)⌉₊
  have h := primes_AP_le_sieve x q a z hq hz2
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hnum : ((x / q : ℕ) + 1 : ℝ) ≤ 2 * t := by
    have : ((x / q : ℕ) : ℝ) ≤ t := Nat.cast_div_le
    linarith
  have hden : (Nat.totient q : ℝ) / q * (Real.log t / 5)
      ≤ (Nat.totient q : ℝ) / q * Real.log z :=
    mul_le_mul_of_nonneg_left hlz (by positivity)
  have hmain : ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z)
      ≤ 10 * x / (Nat.totient q * Real.log t) := by
    calc ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z)
        ≤ (2 * t) / ((Nat.totient q : ℝ) / q * (Real.log t / 5)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 10 * x / (Nat.totient q * Real.log t) := by rw [ht]; field_simp; ring
  have herr' : 160 * t / Real.log t ≤ 160 * x / (Nat.totient q * Real.log t) := by
    have e : 160 * t / Real.log t = 160 * x / (q * Real.log t) := by rw [ht]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hφq hL.le)
  have e : 170 * (x : ℝ) / (Nat.totient q * Real.log t)
      = 10 * x / (Nat.totient q * Real.log t) + 160 * x / (Nat.totient q * Real.log t) := by ring
  linarith

end HilbertDB.BrunTitchmarsh

end
open OMA.S_oeis_a262982
namespace Sun262982

def tri (z : ℕ) := z * (z + 1) / 2

lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (z + 1), by rw [hk]; ring⟩
  · exact ⟨z * (k + 1), by rw [hk]; ring⟩

def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {v | 0 < v.2.1 ∧ 0 < v.2.2 ∧ v.1^4 + (v.2.1^2).totient + tri v.2.2 = n}

lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self, ← pow_two, mul_assoc, mul_comm y.totient y] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy) h

lemma reps_finite (n : ℕ) : (reps n).Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨x,y,z⟩ ⟨hy,hz,h⟩
  change 0 < y at hy
  change 0 < z at hz
  change x^4 + (y^2).totient + tri z = n at h
  rw [square_weight y hy] at h
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have hw := Nat.le_mul_of_pos_right y (Nat.totient_pos.mpr hy)
  have ht : z ≤ tri z := by nlinarith [tri_twice z]
  exact ⟨show x ≤ n by omega, show y ≤ n by omega, show z ≤ n by omega⟩

open Finset
namespace Certificate

-- Bitset method for this sequence
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262982.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262982.R2.H1.lean (via LTS Wiki)
def tris (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (tris i k) ||| (tris (i+2^k) k <<< (tri (i+2^k)-tri i))
def fastPhi : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1,n => if n ≤ 1 then n else
    let p := n.minFac
    let q := n/p
    fastPhi k q * (if q%p = 0 then p else p-1)
def W (i : ℕ) := i * fastPhi 20 i
def shifts (m : ℕ) (j : ℕ) : ℕ :=
  (List.range j).foldl (fun a i => a ||| (m <<< W (i+1))) 0
def multi (m : ℕ) (k : ℕ) :=
  (List.range k).foldl (fun a i =>
     let hit := m <<< (i^4)
     (a.1 ||| hit, a.2 ||| (a.1 &&& hit))) ((0,0) : ℕ × ℕ)
def failx := [0,1,2,6,7,10,11,20,25,26,32,40,82,89,101,105,120,183,305,416,470,500,725,6135,7460,25430,90285].foldl (fun a i => a ||| (1 <<< i)) (0 : ℕ)
def mask (n : ℕ) : ℕ := (1 <<< n)-1

def triangles := (tris 1 12 <<< 1) ||| (tris 4097 11 <<< tri 4097)
def yz := shifts triangles 2000
def exactBits := (multi yz 66).2


lemma fastPhi_eq (k n : ℕ) (hn : n ≤ 2^k) : fastPhi k n = n.totient := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    interval_cases n <;> simp [fastPhi]
  | succ k ih =>
    rw [fastPhi]
    split_ifs with h
    · interval_cases n <;> simp
    let p := n.minFac
    let q := n/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have he : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hq : q ≤ 2^k := by
      rw [pow_succ] at hn
      nlinarith [Nat.mul_le_mul_right q hp.two_le]
    change fastPhi k q * (if q%p=0 then p else p-1) = _
    rw [ih q hq]
    split
    next hd =>
      rw [← he, Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd), mul_comm]
    next hd =>
      have hd' : ¬p ∣ q := fun h' => hd (Nat.mod_eq_zero_of_dvd h')
      rw [← he, Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hd'), Nat.totient_prime hp, mul_comm]

lemma W_eq {y : ℕ} (hy : 0 < y) (hy' : y ≤ 2^20) : W y = (y^2).totient := by
  rw [W, fastPhi_eq _ _ hy', square_weight y hy]

lemma hit_shift {b d n : ℕ} (h : (b <<< d).testBit n = true) :
    ∃ r, b.testBit r = true ∧ r+d = n := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨n-d,h.2, Nat.sub_add_cancel h.1⟩

lemma hit_tri {i k n : ℕ} (hi : 0 < i) (h : (tris i k).testBit n = true) :
    ∃ z > 0, tri z = n + tri i := by
  induction k generalizing i n with
  | zero =>
    have : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨i,hi,by omega⟩
  | succ k ih =>
    rw [tris, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih hi h
    obtain ⟨r,hr,hr'⟩ := hit_shift h
    obtain ⟨z,hz,hz'⟩ := ih (by positivity) hr
    have hle : tri i ≤ tri (i+2^k) :=
      Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.add_le_add_right (Nat.le_add_right _ _) 1))
    exact ⟨z,hz,by omega⟩

lemma triangles_sound {n : ℕ} (h : triangles.testBit n = true) :
    ∃ z > 0, tri z = n := by
  rw [triangles, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨r,hr,hr'⟩ := hit_shift h
    obtain ⟨z,hz,hz'⟩ := hit_tri (by decide) hr
    exact ⟨z,hz, hz'.trans hr'⟩
  · obtain ⟨r,hr,hr'⟩ := hit_shift h
    obtain ⟨z,hz,hz'⟩ := hit_tri (by decide) hr
    exact ⟨z,hz, hz'.trans hr'⟩


lemma shifts_sound {j m n : ℕ} (h : (shifts m j).testBit n = true) :
    ∃ i < j, ∃ r, m.testBit r = true ∧ r+W (i+1) = n := by
  induction j with
  | zero => simp [shifts] at h
  | succ j ih =>
    rw [show shifts m (j+1) = shifts m j ||| (m <<< W (j+1)) by
      simp [shifts,List.range_succ], Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,hi'⟩ := ih h
      exact ⟨i,by omega,hi'⟩
    · exact ⟨j,by omega,hit_shift h⟩

lemma layer_sound {x n : ℕ} (h : (yz <<< x^4).testBit n = true) :
    ∃ u ∈ reps n, u.1 = x := by
  obtain ⟨r,hr,hr'⟩ := hit_shift h
  obtain ⟨i,hi,k,hk,hk'⟩ := shifts_sound (j := 2000) (m := triangles) hr
  obtain ⟨z,hz,hz'⟩ := triangles_sound hk
  rw [W_eq (by omega) (by omega)] at hk'
  exact ⟨(x,i+1,z),⟨i.succ_pos,hz,show x^4+((i+1)^2).totient+tri z = n by omega⟩,rfl⟩

lemma multi_succ (m k : ℕ) : multi m (k+1) =
    ((multi m k).1 ||| (m <<< k^4),
     (multi m k).2 ||| ((multi m k).1 &&& (m <<< k^4))) := by
  simp [multi,List.range_succ]

lemma multi_sound {n k : ℕ} :
    ((multi yz k).1.testBit n = true → ∃ u ∈ reps n, u.1 < k) ∧
    ((multi yz k).2.testBit n = true → 1 < a n) := by
  induction k with
  | zero => simp [multi]
  | succ k ih =>
    rw [multi_succ]
    simp only [Nat.testBit_or, Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · obtain ⟨u,hu,hu'⟩ := ih.1 h
        exact ⟨u,hu,by omega⟩
      · obtain ⟨u,hu,hu'⟩ := layer_sound h
        exact ⟨u,hu,by omega⟩
    · rintro (h|⟨h₁,h₂⟩)
      · exact ih.2 h
      obtain ⟨u,hu,hu'⟩ := ih.1 h₁
      obtain ⟨v,hv,hv'⟩ := layer_sound h₂
      exact (Set.one_lt_ncard (reps_finite n)).mpr
        ⟨u,hu,v,hv,fun e => by rw [e,hv'] at hu'; omega⟩



def exceptional : Finset ℕ := {2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285}

def small : List (ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  (2, (0, 1, 1), (0, 1, 1)),
  (6, (1, 2, 2), (1, 2, 2)),
  (7, (0, 1, 3), (0, 3, 1)),
  (10, (1, 3, 2), (1, 4, 1)),
  (11, (0, 1, 4), (0, 4, 2)),
  (20, (2, 1, 2), (2, 1, 2)),
  (25, (2, 3, 2), (2, 4, 1)),
  (26, (0, 5, 3), (0, 5, 3)),
  (32, (2, 1, 5), (2, 3, 4)),
  (40, (0, 6, 7), (0, 6, 7)),
  (82, (0, 9, 7), (0, 9, 7)),
  (89, (3, 2, 3), (3, 2, 3)),
  (101, (2, 10, 9), (2, 14, 1)),
  (105, (0, 14, 6), (0, 14, 6)),
  (120, (0, 7, 12), (0, 14, 8)),
  (183, (0, 6, 18), (0, 16, 10)),
  (305, (4, 12, 1), (4, 12, 1)),
  (416, (4, 10, 15), (4, 10, 15)),
  (470, (2, 12, 28), (2, 12, 28)),
  (500, (4, 9, 19), (4, 18, 16)),
  (725, (2, 3, 37), (2, 3, 37)),
  (6135, (6, 81, 30), (6, 81, 30)),
  (7460, (5, 35, 109), (5, 130, 34)),
  (25430, (5, 152, 166), (5, 152, 166)),
  (90285, (16, 212, 73), (16, 212, 73))]

def valid (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.2.1 ∧ t.2.1 ≤ 2^20 ∧ 0 < t.2.2 ∧ t.1^4 + W t.2.1 + tri t.2.2 = n)

lemma valid_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t) : t ∈ reps n := by
  obtain ⟨hy,hy',hz,he⟩ := of_decide_eq_true h
  rw [W_eq hy hy'] at he
  exact ⟨hy,hz,he⟩

def bits : List ℕ → ℕ
  | [] => 0
  | i::l => (1 <<< i) ||| bits l

lemma bits_sound {n : ℕ} {l : List ℕ} (h : (bits l).testBit n = true) : n ∈ l := by
  induction l with
  | nil => simp [bits] at h
  | cons i l ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨r,hr,he⟩ := hit_shift h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hr
      exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons.mpr (.inr (ih h))

lemma table_check : small.all (fun v => valid v.1 v.2.1 && valid v.1 v.2.2 &&
    decide (v.1 ∈ exceptional ∨ v.2.1 ≠ v.2.2)) = true := by decide +kernel

lemma table_sound {n : ℕ} (hn : 1 < n) (h : failx.testBit n = true) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional) := by
  rw [show failx = bits (0::1::small.map Prod.fst) by decide +kernel] at h
  have hm := bits_sound h
  simp only [List.mem_cons,List.mem_map] at hm
  rcases hm with h|h|⟨⟨i,u,v⟩,hv,he⟩
  · omega
  · omega
  change i = n at he
  subst i
  have hc := List.all_eq_true.mp table_check _ hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have hu := valid_mem hc.1.1
  refine ⟨(Set.ncard_pos (reps_finite n)).mpr ⟨u,hu⟩,fun ha => ?_⟩
  rcases hc.2 with h|h
  · exact h
  · have hgt : 1 < a n := (Set.one_lt_ncard (reps_finite n)).mpr
      ⟨u,hu,v,valid_mem hc.1.2,h⟩
    omega

lemma range_from_bits {b M : ℕ} (hc : ((b ||| failx) &&& mask M) = mask M)
    (hb : ∀ j, b.testBit j = true → 1 < a j)
    (n : ℕ) (hn : 1 < n) (hM : n < M) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional) := by
  have h := congrArg (fun r => Nat.testBit r n) hc
  have ht : (mask M).testBit n = true := by
    rw [mask, Nat.shiftLeft_eq, one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hM]
  simp only [Nat.testBit_and, Nat.testBit_or, ht,Bool.and_true, Bool.or_eq_true] at h
  rcases h with h|h
  · have := hb n h
    exact ⟨by omega,fun _ => by omega⟩
  · exact table_sound hn h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked : ((exactBits ||| failx) &&& mask 18000001) = mask 18000001 := by
  decide +kernel

set_option maxRecDepth 30000 in
theorem finite_range (n : ℕ) (hn : 1 < n) (hmax : n ≤ 18000000) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional) :=
  range_from_bits (M := 18000001) (b := exactBits) checked
    (fun j => (multi_sound (n := j) (k := 66)).2) n hn (Nat.lt_succ_of_le hmax)

theorem reduce_to_tail (h : ∀ n : ℕ, 18000000 < n → 1 < a n) :
    ∀ n : ℕ, 1 < n → 0 < a n ∧ (a n = 1 → n ∈ exceptional) := by
  intro n hn
  by_cases hmax : n ≤ 18000000
  · exact finite_range n hn hmax
  · have := h n (by omega)
    exact ⟨by omega,fun _ => by omega⟩
end Certificate
def form (x b z : ℕ) := 2*x^4 + 2*b*(b+1) + z*(z+1)

def LocalRep (n m : ℕ) : Prop :=
  ∃ x b z, form x b z ≡ 2*n [MOD m] ∧ (b+1).Coprime m ∧ (2*b+1).Coprime m

open Polynomial in
lemma conic {p : ℕ} [hp : Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (h₃ : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0) :
    ∃ t u : ZMod p, 2*t^2 + u^2 = c ∧ t ≠ 0 ∧ t ≠ -1 := by
  have ho : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h
    · exact False.elim (h₂ (by simpa using (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2)))
    · exact h
  obtain ⟨t,u,hu⟩ := FiniteField.exists_root_sum_quadratic
    (f := C (2 : ZMod p) * X^2) (g := X^2 - C c)
    (by rw [degree_C_mul h₂, degree_X_pow]; rfl)
    (by rw [degree_X_pow_sub_C (by decide)]; rfl) (by rw [ZMod.card, ho])
  have he : 2*t^2 + u^2 = c := by
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, ← add_sub_assoc,
      sub_eq_zero] at hu
    exact hu
  suffices ∃ a b : ZMod p, 2*a^2 + b^2 = c ∧ a ≠ 0 by
    obtain ⟨a,b,hab,ha⟩ := this
    by_cases h : a = -1
    · refine ⟨-a,b,by simpa using hab,neg_ne_zero.mpr ha,?_⟩
      rw [h, neg_neg]
      intro h'
      apply h₂
      linear_combination h'
    · exact ⟨a,b,hab,ha,h⟩
  by_cases ht : t = 0
  · rw [ht, zero_pow (by decide), mul_zero, zero_add] at he
    have hn : u ≠ 0 := by intro h; simp [h, Ne.symm hc] at he
    refine ⟨2*u/3,u/3,?_,div_ne_zero (mul_ne_zero h₂ hn) h₃⟩
    rw [← he]
    field_simp
    ring
  · exact ⟨t,u,he,ht⟩


lemma local_prime (n p : ℕ) (hp : p.Prime) : LocalRep n p := by
  by_cases h2 : p = 2
  · subst p
    exact ⟨0,0,0,(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 n)).symm,
      by decide,by decide⟩
  by_cases h3 : p = 3
  · subst p
    have he : ∀ j : Fin 3, ∃ x z : Fin 2, form x 0 z ≡ 2*j.val [MOD 3] := by decide
    obtain ⟨x,z,h⟩ := he ⟨n%3, Nat.mod_lt _ (by decide)⟩
    exact ⟨x,0,z,h.trans ((Nat.mod_modEq _ _).mul_left 2),by decide,by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (show ¬p ∣ 2 from fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h₃ : (3 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (show ¬p ∣ 3 from fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
  obtain ⟨x,hx⟩ : ∃ x : ℕ, 8*((n:ZMod p)-x^4)+3 ≠ 0 := by
    by_cases h : 8*((n:ZMod p)-0^4)+3 = 0
    · refine ⟨1,?_⟩
      push_cast
      intro h'
      apply pow_ne_zero 3 h₂
      linear_combination h - h'
    · exact ⟨0, by simpa using h⟩
  obtain ⟨t,u,he,ht,ht'⟩ := conic h₂ h₃ _ hx
  let b := (t-1)/2
  let z := (u-1)/2
  have hb : 2*b+1 = t := by unfold b; field_simp; ring
  have hz : 2*z+1 = u := by unfold z; field_simp; ring
  refine ⟨x,b.val,z.val,?_,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    unfold form
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [← hb, ← hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
    linear_combination he
  · apply (ZMod.isUnit_iff_coprime ..).mp
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
    intro h
    apply ht'
    linear_combination 2*h - hb
  · apply (ZMod.isUnit_iff_coprime ..).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val, hb, isUnit_iff_ne_zero] using
      (show IsUnit (2*b+1) from hb.symm ▸ isUnit_iff_ne_zero.mpr ht)


lemma solve_mod (a b : ℕ) {c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) :
    ∃ k : ℕ, a+c*k ≡ b [MOD p] := by
  have : NeZero p := ⟨hp⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime c p).mpr hc
  refine ⟨(↑u⁻¹ * ((b:ZMod p) - a)).val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, Units.mul_inv_cancel_left,
    add_sub_cancel]

lemma lift_linear {a b m c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p)
    (h : a ≡ b [MOD m]) :
    ∃ k : ℕ, a + m*k*c ≡ b [MOD m*p] := by
  obtain ⟨k,hk⟩ := solve_mod (a/m) (b/m) hp hc
  refine ⟨k, ?_⟩
  calc
    a + m*k*c = a%m + m*(a/m+c*k) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div]
      ring
    _ ≡ b%m + m*(b/m) [MOD m*p] := by
      rw [show a%m = b%m from h]
      exact (hk.mul_left' m).add_left _
    _ = b := Nat.mod_add_div _ _

lemma add_vanish (a m p k : ℕ) (hpm : p ∣ m) :
    a + m^2*k ≡ a [MOD m*p] := by
  have h : m*p ∣ m^2*k := by rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hpm) _
  simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_left a

lemma coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m :=
  h.gcd_eq.trans hc

lemma local_lift {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : LocalRep n m) : LocalRep n (m*p) := by
  obtain ⟨x,b,z,hf,hb,hb'⟩ := h
  have h₁ := hb.of_dvd_right hm
  have h₂ := hb'.of_dvd_right hm
  by_cases hp2 : p = 2
  · subst p
    have hd : (2*z+1).Coprime 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    obtain ⟨k,hk⟩ := lift_linear (by decide) hd hf
    refine ⟨x,b,z+m*k,?_,hb.mul_right h₁,hb'.mul_right h₂⟩
    rw [show form x b (z+m*k) = form x b z + m*k*(2*z+1) + m^2*k^2 by unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk
  · have hd : (2*(2*b+1)).Coprime p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).mul_left h₂
    obtain ⟨k,hk⟩ := lift_linear hp.ne_zero hd hf
    have hbk : b+m*k ≡ b [MOD m] := by
      simp [Nat.ModEq]
    have h1 := coprime_congr (hbk.add_right 1) hb
    have h2 := coprime_congr ((hbk.mul_left 2).add_right 1) hb'
    refine ⟨x,b+m*k,z,?_,h1.mul_right (h1.of_dvd_right hm),h2.mul_right (h2.of_dvd_right hm)⟩
    rw [show form x (b+m*k) z = form x b z + m*k*(2*(2*b+1)) + m^2*(2*k^2) by
      unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk


lemma form_congr {x b z x' b' z' m : ℕ} (hx : x ≡ x' [MOD m])
    (hb : b ≡ b' [MOD m]) (hz : z ≡ z' [MOD m]) :
    form x b z ≡ form x' b' z' [MOD m] :=
  (((hx.pow 4).mul_left 2).add ((hb.mul_left 2).mul (hb.add_right 1))).add (hz.mul (hz.add_right 1))

lemma local_all (n m : ℕ) (hm : m ≠ 0) : LocalRep n m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,0,0,Nat.modEq_one,by decide,by decide⟩
  | prime_pow p j hp hj =>
    clear hm
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj' : j = 0
      · simpa [hj'] using local_prime n p hp
      · rw [pow_succ]
        exact local_lift hp (dvd_pow_self p hj') (ih (by omega))
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨x,r,z,hf,hr,hr'⟩ := iha (by omega)
    obtain ⟨y,s,w,hg,hs,hs'⟩ := ihb (by omega)
    obtain ⟨X,hx,hy⟩ := Nat.chineseRemainder hab x y
    obtain ⟨B,hb₁,hb₂⟩ := Nat.chineseRemainder hab r s
    obtain ⟨Z,hz,hw⟩ := Nat.chineseRemainder hab z w
    exact ⟨X,B,Z,(Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(form_congr hx hb₁ hz).trans hf,(form_congr hy hb₂ hw).trans hg⟩,
      (coprime_congr (hb₁.add_right 1) hr).mul_right (coprime_congr (hb₂.add_right 1) hs),
      (coprime_congr ((hb₁.mul_left 2).add_right 1) hr').mul_right
        (coprime_congr ((hb₂.mul_left 2).add_right 1) hs')⟩

lemma first_prime (n d : ℕ) (hd : d ≠ 0) :
    ∃ x b z, form x b z ≡ 2*n [MOD d] ∧ (b+1).Prime ∧
      (b+1).Coprime d ∧ (2*b+1).Coprime d := by
  obtain ⟨x,c,z,hf,hc,hc'⟩ := local_all n d hd
  obtain ⟨_ | b, hq, hq', he⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hd hc
  · omega
  have hb : b ≡ c [MOD d] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) he
  exact ⟨x,b,z,(form_congr (.refl _) hb (.refl _)).trans hf,hq',
    coprime_congr he hc,coprime_congr ((hb.mul_left 2).add_right 1) hc'⟩

lemma second_prime (b z d B : ℕ) (hd : d ≠ 0) (hb : (b+1).Coprime d)
    (hb' : (2*b+1).Coprime d) :
    ∃ w, B < w ∧ (b+d*w+1).Prime ∧ w*(2*b+1+d*w) ≡ 2*z+1 [MOD d] := by
  obtain ⟨L,hL⟩ := solve_mod 0 (2*z+1) hd hb'
  rw [zero_add] at hL
  have hres : b+1+d*L ≡ b+1 [MOD d] := by
    simp [Nat.ModEq]
  obtain ⟨P,hP,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (b+1+d*B)
    (pow_ne_zero 2 hd) ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr
      (coprime_congr hres hb))
  have hq : b+1 ≡ P [MOD d] :=
    (hmod.of_dvd (dvd_pow_self d (by decide)) |>.trans hres).symm
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' (by omega : b+1 ≤ P)).mp hq
  have he : P = b+1+d*w := by omega
  rw [he, sq] at hmod
  have hew : w ≡ L [MOD d] :=
    Nat.ModEq.mul_left_cancel' hd (Nat.ModEq.add_left_cancel (.refl _) hmod)
  refine ⟨w, ?_, ?_, ?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  · rwa [show b+d*w+1 = P by omega]
  · have h : 2*b+1+d*w ≡ 2*b+1 [MOD d] := by
      simp [Nat.ModEq]
    rw [mul_comm]
    exact (h.mul hew).trans hL


lemma triangular_shift {m z W : ℕ} (hm : 0 < m) (hW : 2*z+1+2*(4*m) < W)
    (he : W ≡ 2*z+1 [MOD 4*m]) :
    ∃ s, 0 < s ∧ W = 2*s + 2*(4*m)+1 ∧ s+2*(4*m) ≡ z [MOD 2*m] := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show 2*z+1 ≤ W by omega)).mp he.symm
  have h2 : 2 < t := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*m) h
    omega
  refine ⟨z+2*m*(t-2),?_,?_,?_⟩
  · have : 0 < t-2 := by omega
    positivity
  · have ht' : W = 2*z+1+4*m*t := by omega
    conv_lhs => rw [ht', ← Nat.sub_add_cancel h2.le]
    ring
  · rw [add_assoc, show 2*m*(t-2)+2*(4*m) = 2*m*(t-2+4) by ring]
    simp [Nat.ModEq]

lemma collision {b d w s : ℕ} (h : w*(2*b+1+d*w) = 2*s+2*d+1) :
    (b+d*w+1)*(b+d*w)+tri s = (b+1)*b+tri (s+2*d) := by
  have ht := tri_twice (s+2*d)
  have hs := tri_twice s
  have hw := congrArg (fun a => d*a) h
  nlinarith only [ht, hs, hw]

lemma prime_weight {b : ℕ} (hb : (b+1).Prime) :
    ((b+1)^2).totient = (b+1)*b := by
  rw [square_weight _ hb.pos, Nat.totient_prime hb, Nat.add_sub_cancel]

theorem two_in_progression (n m B : ℕ) (hm : 0 < m) :
    ∃ N > B, N ≡ n [MOD m] ∧ 1 < a N := by
  let d := 4*m
  have hd : 0 < d := by unfold d; omega
  obtain ⟨x,b,z,hf,hq,hb,hb'⟩ := first_prime n d hd.ne'
  obtain ⟨w,hw,hP,hmod⟩ := second_prime b z d (2*z+1+2*d+B) hd.ne' hb hb'
  have hw' : 2*z+1+2*d < w*(2*b+1+d*w) :=
    lt_of_lt_of_le (by omega : 2*z+1+2*d < w) (Nat.le_mul_of_pos_right w (by omega))
  obtain ⟨s,hs,hW,hsz⟩ := triangular_shift hm hw' hmod
  let N := x^4 + (b+1)*b + tri (s+2*d)
  have he : x^4 + (b+d*w+1)*(b+d*w) + tri s = N := by
    unfold N
    rw [add_assoc, collision hW, ← add_assoc]
  refine ⟨N,?_,?_,?_⟩
  · have h1 := Nat.le_mul_of_pos_left w hd
    have h2 := Nat.le_mul_of_pos_left (b+d*w) (by omega : 0 < b+d*w+1)
    omega
  · apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    rw [show 2*N = form x b (s+2*d) by
      unfold N form
      rw [mul_add, tri_twice]
      ring]
    exact (form_congr (.refl _) (.refl _) hsz).trans
      (hf.of_dvd (show 2*m ∣ d from ⟨2, by unfold d; ring⟩))
  · apply (Set.one_lt_ncard (reps_finite N)).mpr
    refine ⟨(x,b+1,s+2*d),⟨hq.pos,by change 0 < s+2*d; omega,?_⟩,
      (x,b+d*w+1,s),⟨hP.pos,hs,?_⟩,?_⟩
    · change x^4+((b+1)^2).totient+tri (s+2*d) = N
      rw [prime_weight hq]
    · change x^4+((b+d*w+1)^2).totient+tri s = N
      rwa [prime_weight hP]
    · intro h
      have : s+2*d = s := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
      omega


lemma floor_aux (f : ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ i, f i < f (i+1))
    (r t : ℕ) (hr : r ≤ f t) :
    ∃ i ≤ t, f i ≤ r ∧ r < f (i+1) := by
  induction t with
  | zero => exact ⟨0,le_rfl, by omega, hr.trans_lt (hs 0)⟩
  | succ t ih =>
    by_cases h : r < f (t+1)
    · by_cases h' : r ≤ f t
      · obtain ⟨i,hi,hi'⟩ := ih h'
        exact ⟨i,by omega,hi'⟩
      · exact ⟨t,by omega,by omega,h⟩
    · exact ⟨t+1, le_rfl, by omega, hr.trans_lt (hs _)⟩

lemma tri_succ (z : ℕ) : tri (z+1) = tri z + z + 1 := by
  nlinarith [tri_twice (z+1), tri_twice z]

lemma fourth_gap {r t : ℕ} (ht : 0 < t) (hr : r ≤ t^4) :
    ∃ x e, x^4 + e = r ∧ e < 4*t^3 := by
  obtain ⟨x,hx,h₁,h₂⟩ := floor_aux (· ^ 4) (by decide)
    (fun i => Nat.pow_lt_pow_left (Nat.lt_succ_self i) (by decide)) r t hr
  refine ⟨x,r-x^4,Nat.add_sub_of_le h₁,?_⟩
  by_cases h : x = t
  · rw [h,Nat.sub_eq_zero_of_le hr]; positivity
  · have hx' : x+1 ≤ t := by omega
    have : (x+1)^4 ≤ x^4 + 4*(x+1)^3 := by nlinarith [Nat.zero_le (x^2)]
    have := Nat.pow_le_pow_left hx' 3
    omega

lemma greedy {n t y : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4)) (hy : y^2 < n) :
    ∃ x z e, 0 < z ∧ e < 4*t^3 ∧ x^4 + (y^2).totient + tri z + e = n := by
  have h := (Nat.totient_le (y^2)).trans_lt hy
  obtain ⟨z,hz,h₁,h₂⟩ := floor_aux tri (by decide)
    (by intro i; rw [tri_succ]; omega) (n-(y^2).totient) (t^4) (by omega)
  rw [tri_succ] at h₂
  have hz' : 0 < z := by
    by_contra! hz'
    rw [show z = 0 by omega, show tri 0 = 0 by decide] at h₂
    omega
  obtain ⟨x,e,he,he'⟩ := fourth_gap ht
    (show n-(y^2).totient-tri z ≤ t^4 by omega)
  exact ⟨x,z,e,hz',he',by omega⟩

open Finset in
theorem short_interval {n t Y k : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4))
    (hY : Y^2 < n) (hk : 4*t^3*k < Y) :
    ∃ N ≤ n, n < N + 4*t^3 ∧ k < a N := by
  classical
  have h : ∀ y ∈ Icc 1 Y, ∃ x z e,
      0 < z ∧ e < 4*t^3 ∧ x^4+(y^2).totient+tri z+e = n := by
    intro y hy
    exact greedy ht hn ((Nat.pow_le_pow_left (mem_Icc.mp hy).2 2).trans_lt hY)
  choose! x z e he using h
  obtain ⟨i,hi,hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Icc 1 Y) (t := range (4*t^3)) (f := e) (n := k)
    (fun y hy => mem_range.mpr (he y hy).2.1) (by simpa using hk)
  have hi' := mem_range.mp hi
  refine ⟨n-i,by omega,by omega,lt_of_lt_of_le hcard ?_⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun y => (x y,y,z y)) ?_ ?_ (reps_finite (n-i))
  · intro y hy
    obtain ⟨hm,hi''⟩ := mem_filter.mp hy
    obtain ⟨hz,_,heq⟩ := he y hm
    exact ⟨(mem_Icc.mp hm).1,hz,show x y ^ 4 + (y ^ 2).totient + tri (z y) = n-i by omega⟩
  · exact fun _ _ _ _ h => congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) h



open Finset

def weight (x y : ℕ) := x^4 + (y^2).totient
abbrev Triple := ℕ × ℕ × ℕ
def value (u : Triple) := weight u.1 u.2.1 + tri u.2.2
def xs (t : ℕ) := Ico t (2*t)
def ys (t : ℕ) := Icc 1 (t^2)
def box (t : ℕ) := xs t ×ˢ ys t ×ˢ ys t
def hits (t : ℕ) := ((box t) ×ˢ (box t)).filter fun uv => value uv.1 = value uv.2
def diagonal (t : ℕ) := (hits t).filter fun uv => uv.1.2.2 = uv.2.2.2
def offdiag (t : ℕ) := (hits t).filter fun uv => uv.1.2.2 ≠ uv.2.2.2

lemma xs_card (t : ℕ) : #(xs t) = t := by simp [xs]; omega
lemma ys_card (t : ℕ) : #(ys t) = t^2 := by simp [ys]
lemma box_card (t : ℕ) : #(box t) = t^5 := by simp [box, xs_card, ys_card]; ring

lemma box_mem {t x y z : ℕ} : (x,y,z) ∈ box t ↔
    (t ≤ x ∧ x < 2*t) ∧ (1 ≤ y ∧ y ≤ t^2) ∧ 1 ≤ z ∧ z ≤ t^2 := by
  simp [box,xs,ys]

lemma weight_le {t x y : ℕ} (hx : x ∈ xs t) (hy : y ∈ ys t) :
    weight x y ≤ 17*t^4 := by
  have h := Nat.pow_le_pow_left (mem_Ico.mp hx).2.le 4
  have h' := (Nat.totient_le _).trans (Nat.pow_le_pow_left (mem_Icc.mp hy).2 2)
  unfold weight
  nlinarith only [h,h']

lemma box_value {t : ℕ} {u : Triple} (h : u ∈ box t) :
    t^4 ≤ value u ∧ value u ≤ 18*t^4 := by
  obtain ⟨x,y,z⟩ := u
  obtain ⟨hx,hy,hz⟩ := box_mem.mp h
  change t^4 ≤ weight x y + tri z ∧ weight x y + tri z ≤ 18*t^4
  constructor
  · unfold weight
    exact le_trans (Nat.pow_le_pow_left hx.1 4) (by omega)
  · have ht : tri z ≤ z^2 := by nlinarith [tri_twice z,hz.1]
    have hw := weight_le (t := t) (x := x) (y := y) (mem_Ico.mpr hx) (mem_Icc.mpr hy)
    nlinarith only [hw, ht, Nat.pow_le_pow_left hz.2 2]

def DivBound (t D : ℕ) := ∀ n ≤ 36*t^4, #n.divisors ≤ D

lemma diag_bound {t D : ℕ} (h : DivBound t D) : #(diagonal t) ≤ D*t^6 := by
  rw [show t^6 = #(box t ×ˢ xs t) by rw [card_product,box_card,xs_card];ring]
  refine card_le_mul_card_image_of_maps_to
    (f := fun uv => (uv.1,uv.2.1)) ?_ D ?_
  · rintro ⟨u,v⟩ huv
    obtain ⟨hm,_⟩ := mem_filter.mp (mem_filter.mp huv).1
    exact mem_product.mpr ⟨(mem_product.mp hm).1, (mem_product.mp (mem_product.mp hm).2).1⟩
  rintro ⟨⟨x,y,z⟩,x'⟩ hu
  have hle : value (x,y,z) ≤ 18*t^4 := (box_value (mem_product.mp hu).1).2
  apply le_trans _ (h (value (x,y,z) - (x'^4+tri z)) (by omega))
  refine card_le_card_of_injOn (fun uv => uv.2.2.1) ?_ ?_
  · rintro ⟨⟨a,b,c⟩,⟨e,f,g⟩⟩ hm
    simp only [mem_coe, mem_filter, hits, diagonal, mem_product,
      Prod.mk.injEq] at hm
    rcases hm with ⟨⟨⟨⟨_,hv⟩,he⟩,rfl⟩,⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩
    have hf : 0 < f := (box_mem.mp hv).2.1.1
    rw [he]
    simp only [value, weight, square_weight f hf]
    rw [show e^4+f*f.totient+tri c-(e^4+tri c) = f*f.totient by omega]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hf (Nat.totient_pos.mpr hf)).ne'⟩
  · rintro ⟨⟨a,b,c⟩,⟨e,f,g⟩⟩ h₁ ⟨⟨i,j,k⟩,⟨l,o,p⟩⟩ h₂ he
    simp only [mem_coe, mem_filter, diagonal, Prod.mk.injEq] at h₁ h₂
    change f = o at he
    simp only [Prod.mk.injEq]
    grind


lemma tri_diff {a b z w : ℕ} (he : a+tri z = b+tri w) :
    (z+w+1)*z + 2*a = (z+w+1)*w + 2*b := by
  nlinarith only [tri_twice z, tri_twice w, he]

lemma tri_divisor {a b z w : ℕ} (he : a+tri z = b+tri w) (hne : z ≠ w) :
    z+w+1 ∈ (2*(a-b+(b-a))).divisors := by
  have ht := tri_diff he
  apply Nat.mem_divisors.mpr
  rcases lt_or_gt_of_ne hne with h | h
  · have hp := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < z+w+1)
    refine ⟨⟨w-z, ?_⟩,by omega⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · have hp := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < z+w+1)
    refine ⟨⟨z-w, ?_⟩,by omega⟩
    rw [Nat.mul_sub_left_distrib]
    omega

lemma tri_unique {a b z w u v : ℕ} (he : a+tri z = b+tri w) (he' : a+tri u = b+tri v)
    (hs : z+w+1 = u+v+1) : z = u ∧ w = v := by
  have h := tri_diff he
  have h' := tri_diff he'
  rw [← hs] at h'
  have heq : (z+w+1)*(z+v) = (z+w+1)*(u+w) := by rw [mul_add,mul_add]; omega
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < z+w+1) heq
  omega

lemma off_bound {t D : ℕ} (h : DivBound t D) : #(offdiag t) ≤ D*t^6 := by
  rw [show t^6 = #((xs t ×ˢ ys t) ×ˢ (xs t ×ˢ ys t)) by
    simp only [card_product, xs_card,ys_card]; ring]
  refine card_le_mul_card_image_of_maps_to
    (f := fun uv => ((uv.1.1,uv.1.2.1),(uv.2.1,uv.2.2.1))) ?_ D ?_
  · rintro ⟨u,v⟩ huv
    simp only [offdiag,hits,mem_filter,mem_product,box] at huv ⊢
    tauto
  rintro ⟨⟨x,y⟩,⟨a,b⟩⟩ hu
  simp only [mem_product] at hu
  have h1 := weight_le hu.1.1 hu.1.2
  have h2 := weight_le hu.2.1 hu.2.2
  apply le_trans _ (h (2*(weight x y-weight a b+(weight a b-weight x y))) (by omega))
  refine card_le_card_of_injOn (fun uv => uv.1.2.2+uv.2.2.2+1) ?_ ?_
  · rintro ⟨⟨i,j,z⟩,⟨k,l,w⟩⟩ hm
    simp only [mem_coe,mem_filter,hits,offdiag,Prod.mk.injEq] at hm
    rcases hm with ⟨⟨⟨_,he⟩,hne⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    exact tri_divisor he hne
  · rintro ⟨⟨i,j,z⟩,⟨k,l,w⟩⟩ hm ⟨⟨c,d,u⟩,⟨e,f,v⟩⟩ hn he
    simp only [mem_coe,mem_filter,hits,offdiag,Prod.mk.injEq] at hm hn
    rcases hm with ⟨⟨⟨_,h₁⟩,_⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    rcases hn with ⟨⟨⟨_,h₂⟩,_⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    simp only [value] at h₁ h₂
    obtain ⟨rfl,rfl⟩ := tri_unique h₁ h₂ he
    rfl

lemma hits_bound {t D : ℕ} (h : DivBound t D) : #(hits t) ≤ 2*(D*t^6) := by
  have he : #(diagonal t) + #(offdiag t) = #(hits t) :=
    card_filter_add_card_filter_not ..
  have := diag_bound h
  have := off_bound h
  omega


lemma collision_cs (t : ℕ) (s : Finset ℕ) :
    #{u ∈ box t | value u ∈ s}^2 ≤ #s * #(hits t) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  apply le_trans (b := #s * ∑ i ∈ s, #{u ∈ box t | value u = i}^2)
  · simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) s 1
      (fun i => #{u ∈ box t | value u = i})
  · apply Nat.mul_le_mul_left
    have he (i : ℕ) :
        #{u ∈ box t | value u = i}^2 = #{uv ∈ hits t | value uv.1 = i} := by
      rw [sq, ← card_product]
      congr 1
      ext ⟨u,v⟩
      simp only [hits, mem_product,mem_filter]
      grind
    simp_rw [he]
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le .. 

noncomputable def abundant (t k : ℕ) := (Icc (t^4) (18*t^4)).filter fun i => k < a i

lemma few_small {t k : ℕ} (ht : 0 < t) :
    #{u ∈ box t | value u ∉ abundant t k} ≤ k*(18*t^4) := by
  have he : 18*t^4 = #(Icc 1 (18*t^4)) := by simp
  rw [he]
  refine card_le_mul_card_image_of_maps_to (f := value) ?_ k ?_
  · intro u hu
    obtain ⟨hl,hr⟩ := box_value (mem_filter.mp hu).1
    exact mem_Icc.mpr ⟨le_trans (by positivity : 0 < t^4) hl,hr⟩
  intro i _
  by_cases hi : k < a i
  · rw [filter_eq_empty_iff.mpr ?_,card_empty]
    · exact Nat.zero_le _
    intro u hu hval
    obtain ⟨hm,hne⟩ := mem_filter.mp hu
    apply hne
    exact mem_filter.mpr ⟨mem_Icc.mpr (box_value hm),hval.symm ▸ hi⟩
  · apply le_trans _ (le_of_not_gt hi)
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (reps_finite i)
    rintro ⟨x,y,z⟩ h
    obtain ⟨hu,hval⟩ := mem_filter.mp h
    obtain ⟨_,hy,hz⟩ := box_mem.mp (mem_filter.mp hu).1
    exact ⟨hy.1,hz.1,hval⟩

theorem abundance {t k D : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hD : DivBound t D) :
    t^4 ≤ 8*D*#(abundant t k) := by
  let s := abundant t k
  have h1 : t^5 ≤ 2*#{u ∈ box t | value u ∈ s} := by
    have he : #{u ∈ box t | value u ∈ s} + #{u ∈ box t | value u ∉ s} = t^5 :=
      (card_filter_add_card_filter_not _).trans (box_card t)
    have h' := few_small (k := k) ht
    change #{u ∈ box t | value u ∉ s} ≤ k*(18*t^4) at h'
    nlinarith only [he,h',Nat.mul_le_mul_right (t^4) hk]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^6)
  calc
    t^4 * t^6 = (t^5)^2 := by ring
    _ ≤ (2*#{u ∈ box t | value u ∈ s})^2 := Nat.pow_le_pow_left h1 _
    _ = 4 * #{u ∈ box t | value u ∈ s}^2 := by ring
    _ ≤ 4 * (#s * (2*(D*t^6))) := Nat.mul_le_mul_left _
      ((collision_cs t s).trans (Nat.mul_le_mul_left _ (hits_bound hD)))
    _ = 8*D*#(abundant t k)*t^6 := by unfold s; ring



lemma prime_power_bound (p e j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    (e+1)^j ≤ (if p < 2^j then j^j else 1) * p^e := by
  split_ifs with h
  · have he : e+1 ≤ j*(2^(e/j)) := by
      apply le_trans _ (Nat.mul_le_mul_left j (show e/j+1 ≤ 2^(e/j) from Nat.lt_two_pow_self))
      rw [mul_add, mul_one]
      have := Nat.mod_add_div e j
      have := Nat.mod_lt e hj
      omega
    calc
      (e+1)^j ≤ (j*2^(e/j))^j := Nat.pow_le_pow_left he _
      _ = j^j*2^(e/j*j) := by rw [mul_pow,pow_mul]
      _ ≤ j^j*p^e := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right
        (by decide : 0 < 2) (Nat.div_mul_le_self e j)).trans (Nat.pow_le_pow_left hp _))
  · rw [one_mul]
    calc
      (e+1)^j ≤ (2^e)^j := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^j)^e := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ p^e := Nat.pow_le_pow_left (by omega) _

lemma divisor_power (n j : ℕ) (hj : 0 < j) :
    (#n.divisors)^j ≤ (j^j)^(2^j)*n := by
  by_cases hn : n = 0
  · simp [hn,hj.ne']
  have he : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn
  have hsmall : #{p ∈ n.primeFactors | p < 2^j} ≤ 2^j := by
    apply le_trans (b := #(range (2^j))) (card_le_card ?_) (by simp)
    intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^j then j^j else 1)*p^n.factorization p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
        prime_power_bound p _ _ (Nat.prime_of_mem_primeFactors hp).two_le hj
    _ = (j^j)^#{p ∈ n.primeFactors | p < 2^j}*n := by
      rw [prod_mul_distrib,he,← prod_filter,prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hsmall)

theorem abundance_power {t k j : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hj : 0 < j) :
    (t^4)^(j-1) ≤ 8^j*(j^j)^(2^j)*36*(#(abundant t k))^j := by
  obtain ⟨n,hn,hmax⟩ := (range (36*t^4+1)).exists_max_image
    (fun i => #i.divisors) (nonempty_range_add_one)
  have hD : DivBound t (#n.divisors) := fun i hi => hmax i (mem_range.mpr (by omega))
  have hdiv := (divisor_power n j hj).trans
    (Nat.mul_le_mul_left _ (show n ≤ 36*t^4 from Nat.le_of_lt_succ (mem_range.mp hn)))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^4)
  calc
    _ = (t^4)^j := by rw [← pow_succ, Nat.sub_add_cancel hj]
    _ ≤ (8 * #n.divisors * #(abundant t k))^j := Nat.pow_le_pow_left (abundance ht hk hD) j
    _ = 8^j * (#n.divisors)^j * (#(abundant t k))^j := by rw [mul_pow,mul_pow]
    _ ≤ 8^j * ((j^j)^(2^j)*(36*t^4)) * (#(abundant t k))^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdiv)
    _ = _ := by ring


namespace Lift


abbrev V (d : ℕ) := ZMod (2*d)
abbrev Plane (d : ℕ) := V d × V d
variable {d : ℕ} [NeZero d]

lemma half_add (d : ℕ) : (d : V d) + d = 0 := by
  simpa [two_mul] using ZMod.natCast_self (2*d)

lemma half_ne (d : ℕ) [NeZero d] : (d : V d) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos d) (by have := NeZero.pos d; omega)

lemma exchange (hd : ∃ k : ℕ, d = 2^k) {r : V d} (hr : r ≠ 0) :
    ∃ s : V d, s*r = d := by
  have hg : r.val.gcd (2*d) ∣ d := by
    obtain ⟨k,hk⟩ := hd
    have h : r.val.gcd (2*d) ∣ 2^(k+1) := by
      rw [pow_succ', ← hk]
      exact Nat.gcd_dvd_right .. 
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
    have hlt : j < k+1 := by
      by_contra! h'
      rw [le_antisymm hj h', pow_succ', ← hk] at he
      have hne : r.val ≠ 0 := mt (ZMod.val_eq_zero r).mp hr
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.gcd_dvd_left r.val (2*d))
      have := r.val_lt
      omega
    exact he.symm ▸ (show 2^j ∣ d by rw [hk];exact pow_dvd_pow _ (by omega))
  obtain ⟨m,hm⟩ := hg
  have he := congrArg (Int.cast : ℤ → V d) (Nat.gcd_eq_gcd_ab r.val (2*d))
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul, ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_mul,add_zero] at he
  refine ⟨(m : V d) * (r.val.gcdA (2*d) : V d), ?_⟩
  calc
    _ = (↑(r.val.gcd (2*d)) : V d) * m := by rw [he]; ring
    _ = _ := by rw [← Nat.cast_mul, ← hm]

def sign (u : V d) : ℤ := (if u = 0 then 1 else 0) - (if u = d then 1 else 0)

omit [NeZero d] in
lemma sign_shift (u : V d) : sign (u+(d : V d)) = -sign u := by
  have h : u+d = 0 ↔ u = d := by
    conv_lhs => rhs; rw [← half_add d]
    exact add_left_inj _
  simp only [sign, h, add_eq_right]
  ring

def incidence (l r : Plane d) := sign (l.2 - r.2 - l.1*r.1)

lemma cancellation (hd : ∃ k : ℕ, d = 2^k) (r s : Plane d) (h : r.1 ≠ s.1) :
    ∑ l : Plane d, incidence l r * incidence l s = 0 := by
  obtain ⟨t,ht⟩ := exchange hd (sub_ne_zero.mpr h)
  let e : Plane d ≃ Plane d := Equiv.addRight (t,t*r.1)
  have he (l : Plane d) : incidence (e l) r * incidence (e l) s =
      -(incidence l r * incidence l s) := by
    change sign (l.2+t*r.1-r.2-(l.1+t)*r.1) * sign (l.2+t*r.1-s.2-(l.1+t)*s.1) = _
    rw [show l.2+t*r.1-r.2-(l.1+t)*r.1 = l.2-r.2-l.1*r.1 by ring,
      show l.2+t*r.1-s.2-(l.1+t)*s.1 = l.2-s.2-l.1*s.1+d by rw [← ht];ring,
      sign_shift, mul_neg]
    rfl
  have H := e.sum_comp (fun l => incidence l r * incidence l s)
  simp only [he,sum_neg_distrib] at H
  omega


lemma diagonal_sum (r : Plane d) :
    ∑ l : Plane d, incidence l r * incidence l r = 4*(d:ℤ) := by
  rw [Fintype.sum_prod_type]
  have hr (a v : V d) : incidence (a,v) r * incidence (a,v) r =
      (if v = r.2+a*r.1 then (1:ℤ) else 0) + (if v = r.2+a*r.1+d then 1 else 0) := by
    have h₁ : v - r.2 - a*r.1 = 0 ↔ v = r.2+a*r.1 := by rw [sub_sub, sub_eq_zero]
    have h₂ : v - r.2 - a*r.1 = d ↔ v = r.2+a*r.1+d := by
      rw [sub_sub, sub_eq_iff_eq_add, add_comm (d:V d)]
    simp only [incidence,sign,h₁,h₂]
    have := half_ne d
    split_ifs <;> norm_num1
    all_goals grind
  simp_rw [hr,sum_add_distrib]
  simp [V,ZMod.card]
  ring

lemma correlation (hd : ∃ k : ℕ, d = 2^k) (r s : Plane d) :
    ∑ l : Plane d, incidence l r * incidence l s ≤ if r = s then 4*(d:ℤ) else 0 := by
  split
  next h => rw [h,diagonal_sum]
  next h =>
    by_cases he : r.1 = s.1
    · have hn : r.2 ≠ s.2 := fun h' => h (Prod.ext he h')
      apply sum_nonpos
      intro l _
      simp only [incidence,sign,he]
      split_ifs <;> norm_num <;> grind
    · exact (cancellation hd r s he).le

lemma sumsq (hd : ∃ k : ℕ, d = 2^k) (B : Finset (Plane d)) :
    ∑ l : Plane d, (∑ r ∈ B, incidence l r)^2 ≤ 4*(d:ℤ)*#B := by
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ B, 4*(d:ℤ) := by
      refine sum_le_sum fun r hr => ?_
      rw [sum_comm]
      apply le_trans (sum_le_sum (fun s (_ : s ∈ B) => correlation hd r s))
      simp [hr]
    _ = _ := by simp [mul_comm]

def imbalance (A B : Finset (Plane d)) : ℤ := ∑ l ∈ A, ∑ r ∈ B, incidence l r

lemma imbalance_sq (hd : ∃ k : ℕ, d = 2^k) (A B : Finset (Plane d)) :
    (imbalance A B)^2 ≤ 4*(d:ℤ)*#A*#B := by
  let f (l : Plane d) := ∑ r ∈ B, incidence l r
  calc
    (imbalance A B)^2 ≤ (#A:ℤ)*∑ l ∈ A, f l^2 := by
      simpa [imbalance,f] using sum_mul_sq_le_sq_mul_sq A (fun _ => 1) f
    _ ≤ (#A:ℤ)*(4*(d:ℤ)*#B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_univ_sum_of_nonneg (s := A) (fun l => sq_nonneg (f l))).trans (sumsq hd B)
    _ = _ := by ring



def ind (d n v : ℕ) : ℤ := if n ≡ v [MOD d] then 1 else 0

lemma sign_ind (d : ℕ) [NeZero d] (n v : ℕ) :
    sign ((n : V d) - (v : V d)) = 2 * ind (2*d) n v - ind d n v := by
  let u : V d := (n : V d) - (v : V d)
  have hzero : u = 0 ↔ n ≡ v [MOD 2*d] := by
    unfold u; rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
  have hdvd : d ∣ u.val ↔ n ≡ v [MOD d] := by
    let f := ZMod.castHom (dvd_mul_left d 2) (ZMod d)
    have h : (u.val : ZMod d) = f u := ZMod.natCast_val u
    rw [← ZMod.natCast_eq_zero_iff,h]
    unfold u
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
  have hor : n ≡ v [MOD d] ↔ u = 0 ∨ u = d := by
    rw [← hdvd]
    constructor
    · intro h
      by_cases hz : u = 0
      · exact .inl hz
      have he := Nat.eq_of_dvd_of_lt_two_mul (mt (ZMod.val_eq_zero _).mp hz) h u.val_lt
      exact .inr ((ZMod.natCast_zmod_val u).symm.trans (by rw [he]))
    · rintro (h|h)
      · rw [h];simp
      · rw [h,ZMod.val_natCast,Nat.mod_eq_of_lt (by have := NeZero.pos d; omega)]
  change sign u = _
  simp only [ind,sign,← hzero,hor]
  have := half_ne d
  split_ifs <;> norm_num <;> grind

abbrev Index := ℕ × ℕ
def leftPt (d n : ℕ) (i : Index) : Plane d :=
  (i.2, (n : V d) - i.1^4 - tri i.2)
def rightPt (d : ℕ) (j : Index) : Plane d :=
  (j.2, ((j.1^2).totient : V d) + tri j.2)
def total (i j : Index) := i.1^4 + (j.1^2).totient + tri (i.2+j.2)
def R (d n : ℕ) (A B : Finset Index) := ∑ i ∈ A, ∑ j ∈ B, ind d n (total i j)

lemma tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b := by
  nlinarith only [tri_twice (a+b), tri_twice a, tri_twice b]

lemma incident (d : ℕ) [NeZero d] (n : ℕ) (i j : Index) :
    incidence (leftPt d n i) (rightPt d j) =
      2*ind (2*d) n (total i j) - ind d n (total i j) := by
  rw [← sign_ind]
  simp only [incidence,leftPt,rightPt,total,tri_add]
  congr 1
  push_cast
  ring

theorem lift_bound (hd : ∃ k : ℕ, d = 2^k) {n : ℕ} {A B : Finset Index}
    (ha : Set.InjOn (leftPt d n) ↑A) (hb : Set.InjOn (rightPt d) ↑B) :
    (2*R (2*d) n A B - R d n A B)^2 ≤ 4*(d:ℤ)*#A*#B := by
  have h := imbalance_sq hd (A.image (leftPt d n)) (B.image (rightPt d))
  rw [card_image_of_injOn ha,card_image_of_injOn hb,imbalance,sum_image ha] at h
  simp_rw [sum_image hb,incident,sum_sub_distrib,← mul_sum] at h
  exact h



lemma ind_pair (d : ℕ) [NeZero d] (n c z : ℕ) :
    ind (2*d) n (c+tri z) + ind (2*d) n (c+tri (2*d+z)) = ind d n (c+tri z) := by
  have hT : tri (2*d+z) = tri z+d+(2*d)*(d+z) := by
    nlinarith only [tri_twice z,tri_twice (2*d+z)]
  have hT' : ((c+tri (2*d+z) : ℕ) : V d) = ((c+tri z : ℕ) : V d) + d := by
    rw [hT, Nat.cast_add,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self]
    simp [add_assoc]
  have hZ : (n:V d) - ↑(c+tri (2*d+z)) = (n:V d) - ↑(c+tri z) + d := by
    rw [hT']
    have h : -(d:V d) = d := neg_eq_of_add_eq_zero_left (half_add d)
    rw [sub_add_eq_sub_sub, sub_eq_add_neg _ (d:V d),h]
  have hm : c+tri (2*d+z) ≡ c+tri z [MOD d] := by
    have hf : c+tri (2*d+z) ≡ c+tri z + d [MOD 2*d] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add (c+tri z)]
      exact hT'
    exact (hf.of_dvd (dvd_mul_left _ _)).trans (by simp [Nat.ModEq])
  have hi : ind d n (c+tri (2*d+z)) = ind d n (c+tri z) := by
    unfold ind
    simp only [show (n ≡ c+tri (2*d+z) [MOD d]) ↔ (n ≡ c+tri z [MOD d]) from
      ⟨fun h => h.trans hm,fun h => h.trans hm.symm⟩]
  have hs := sign_ind d n (c+tri (2*d+z))
  rw [hZ,sign_shift,sign_ind,hi] at hs
  omega

lemma uniform_tri (k n c b : ℕ) :
    ∑ a ∈ range (2*2^k), ind (2^k) n (c+tri (a+b)) = 2 := by
  induction k with
  | zero => simp [ind,Nat.modEq_one]
  | succ k ih =>
    rw [pow_succ',two_mul (2*2^k),sum_range_add,← sum_add_distrib]
    simpa only [add_assoc, ind_pair] using
      (show ∑ a ∈ range (2*2^k), ind (2^k) n (c+tri (a+b)) = 2 from ih)

def leftBox (X : Finset ℕ) (m : ℕ) := X ×ˢ range (2*m)
def rightBox (Y : Finset ℕ) (m : ℕ) := Y ×ˢ Icc 1 m

lemma uniform_start (X Y : Finset ℕ) (k n : ℕ) :
    R (2^k) n (leftBox X (2^k)) (rightBox Y (2^k)) =
      2*(#X:ℤ)*#Y*2^k := by
  unfold R leftBox rightBox
  rw [sum_product]
  simp only [sum_product,total]
  have he (x : ℕ) : ∑ a ∈ range (2*2^k), ∑ y ∈ Y, ∑ b ∈ Icc 1 (2^k),
      ind (2^k) n (x^4+(y^2).totient+tri (a+b)) = (#Y:ℤ)*2^k*2 := by
    rw [sum_comm]
    have h (y : ℕ) : ∑ a ∈ range (2*2^k), ∑ b ∈ Icc 1 (2^k),
        ind (2^k) n (x^4+(y^2).totient+tri (a+b)) = (2:ℤ)^k*2 := by
      rw [sum_comm]
      simp [uniform_tri]
    simp_rw [h]
    simp [mul_assoc]
  simp_rw [he]
  simp
  ring


def Sep (m : ℕ) (X Y : Finset ℕ) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, x^4 ≡ x'^4 [MOD 2*m] → x = x') ∧
  (∀ y ∈ Y, ∀ y' ∈ Y, (y^2).totient ≡ (y'^2).totient [MOD 2*m] → y = y')

lemma points_injective {m : ℕ} {X Y : Finset ℕ} (S : Sep m X Y) (hm : m ∣ d) (n : ℕ) :
    Set.InjOn (leftPt d n) ↑(leftBox X m) ∧
    Set.InjOn (rightPt d) ↑(rightBox Y m) := by
  have hm' := Nat.le_of_dvd (NeZero.pos d) hm
  have hd := NeZero.pos d
  constructor
  · rintro ⟨x,a⟩ ha ⟨x',a'⟩ ha' h
    simp only [mem_coe,leftBox,mem_product,mem_range] at ha ha'
    simp only [leftPt,Prod.mk.injEq] at h
    have he : a = a' := ((ZMod.natCast_eq_natCast_iff ..).mp h.1).eq_of_lt_of_lt
      (by omega) (by omega)
    subst a'
    have hpow := sub_right_injective (sub_left_inj.mp h.2)
    have hh : x^4 ≡ x'^4 [MOD 2*d] := (ZMod.natCast_eq_natCast_iff ..).mp (by
      push_cast; exact hpow)
    rw [S.1 x ha.1 x' ha'.1 (hh.of_dvd (mul_dvd_mul_left _ hm))]
  · rintro ⟨y,b⟩ hb ⟨y',b'⟩ hb' h
    simp only [mem_coe,rightBox,mem_product,mem_Icc] at hb hb'
    simp only [rightPt,Prod.mk.injEq] at h
    have he : b = b' := ((ZMod.natCast_eq_natCast_iff ..).mp h.1).eq_of_lt_of_lt
      (by omega) (by omega)
    subst b'
    have hh : (y^2).totient ≡ (y'^2).totient [MOD 2*d] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (add_right_cancel h.2)
    rw [S.2 y hb.1 y' hb'.1 (hh.of_dvd (mul_dvd_mul_left _ hm))]

lemma iterate_step {r s L d : ℤ} (_hL : 0 ≤ L) (_hd : 0 ≤ d)
    (h : (d*r-L)^2 ≤ 2*d^3*L) (h' : (2*s-r)^2 ≤ 4*d*L) :
    (2*d*s-L)^2 ≤ 2*(2*d)^3*L := by
  nlinarith only [h,mul_le_mul_of_nonneg_left h' (sq_nonneg d),
    sq_nonneg ((d*r-L)-d*(2*s-r)),show 0 ≤ d^3*L by positivity]

def volume (m : ℕ) (X Y : Finset ℕ) : ℤ := 2*#X*#Y*(m:ℤ)^2

lemma volume_eq (m : ℕ) (X Y : Finset ℕ) :
    volume m X Y = (#(leftBox X m):ℤ)*#(rightBox Y m) := by
  simp [volume,leftBox,rightBox]
  ring

lemma iterated_bound {m : ℕ} (hm : ∃ k : ℕ, m = 2^k) {X Y : Finset ℕ}
    (S : Sep m X Y) (j n : ℕ) :
    ((↑(2^j*m : ℕ):ℤ)*R (2^j*m) n (leftBox X m) (rightBox Y m) - volume m X Y)^2 ≤
      2 * (↑(2^j*m : ℕ):ℤ)^3 * volume m X Y := by
  obtain ⟨k,rfl⟩ := hm
  induction j with
  | zero =>
    rw [pow_zero,one_mul,uniform_start]
    unfold volume
    push_cast
    rw [show (2:ℤ)^k*(2*#X*#Y*2^k)-2*#X*#Y*(2^k)^2 = 0 by ring,zero_pow (by decide)]
    positivity
  | succ j ih =>
    rw [pow_succ' 2 j,mul_assoc,Nat.cast_mul (2:ℕ),Nat.cast_ofNat]
    apply iterate_step (by unfold volume; positivity) (by positivity) ih
    obtain ⟨ha,hb⟩ := points_injective S (dvd_mul_left _ (2^j)) n
    rw [volume_eq,← mul_assoc (4 * (_:ℤ))]
    have HH := lift_bound (d := 2^j*2^k) (n := n) (A := leftBox X (2^k)) (B := rightBox Y (2^k)) ⟨j+k,(pow_add 2 j k).symm⟩ ha hb
    exact HH



def Xs (t : ℕ) := (range t).image fun i => 4*i+1
def Ps (m : ℕ) := (Nat.primesLE m).erase 2

lemma Xs_card (t : ℕ) : #(Xs t) = t := by
  rw [Xs,card_image_of_injOn,card_range]
  intro i _ j _ he
  change 4*i+1 = 4*j+1 at he
  omega

lemma Ps_card {m : ℕ} (hm : 2 ≤ m) : #(Ps m) = m.primeCounting - 1 := by
  rw [Ps,card_erase_of_mem, Nat.primesLE_card_eq_primeCounting]
  simp [Nat.mem_primesLE,hm,Nat.prime_two]

lemma prime_mem {y m : ℕ} (h : y ∈ Ps m) : Odd y ∧ y.Prime ∧ y ≤ m := by
  obtain ⟨hy,h⟩ := mem_erase.mp h
  have h' := Nat.mem_primesLE.mp h
  exact ⟨h'.2.odd_of_ne_two hy,h'.2,h'.1⟩

lemma cancel_odd {m a b c : ℕ} (hm : ∃ k : ℕ, m = 2^k) (hc : Odd c)
    (he : c*a ≡ c*b [MOD m]) : a ≡ b [MOD m] := by
  obtain ⟨k,rfl⟩ := hm
  exact he.cancel_left_of_coprime (hc.coprime_two_left.pow_left k)

lemma square_cancel {m a b : ℕ} (hm : ∃ k : ℕ, m = 2^k)
    (ha : ∃ j, a = 4*j+1) (hb : ∃ j, b = 4*j+1) (he : a^2 ≡ b^2 [MOD 2*m]) :
    a ≡ b [MOD m] := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨l,hl⟩ := hb
  let c := 2*(j+l)+1
  have hc : 2*c = a+b := by unfold c; omega
  apply cancel_odd hm (show Odd c from ⟨j+l,rfl⟩)
  apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
  rw [← mul_assoc, ← mul_assoc, hc, show (a+b)*a = a^2+a*b by ring,
     show (a+b)*b = b^2+a*b by ring]
  exact he.add_right _

lemma square_residue (i : ℕ) : ∃ j : ℕ, (4*i+1)^2 = 4*j+1 := by
  exact ⟨4*i^2+2*i,by ring⟩

lemma box_sep {t : ℕ} (ht : ∃ k : ℕ, t = 2^k) : Sep (16*t^2) (Xs t) (Ps (16*t^2)) := by
  have H : ∃ k : ℕ, 8*t^2 = 2^k := by
    obtain ⟨k,rfl⟩ := ht
    exact ⟨3+k*2,by rw [pow_add,pow_mul];ring⟩
  have H' : ∃ k : ℕ, 16*t^2 = 2^k := by
    obtain ⟨k,hk⟩ := H
    exact ⟨k+1,by rw [pow_succ' 2 k,← hk];ring⟩
  constructor
  · intro x hx u hu he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    rw [show (4*i+1)^4 = ((4*i+1)^2)^2 by ring,
        show (4*j+1)^4 = ((4*j+1)^2)^2 by ring] at he
    have hs := square_cancel H' (square_residue i) (square_residue j) he
    rw [show 16*t^2 = 2*(8*t^2) by ring] at hs
    have h := square_cancel H ⟨i,rfl⟩ ⟨j,rfl⟩ hs
    have := Nat.le_self_pow (n:=2) (by decide) t
    apply h.eq_of_lt_of_lt <;> simp only [mem_range] at * <;> omega
  · intro y hy z hz he
    obtain ⟨⟨i,hi⟩,hp,hl⟩ := prime_mem hy
    obtain ⟨⟨j,hj⟩,hq,hr⟩ := prime_mem hz
    rw [square_weight _ hp.pos,square_weight _ hq.pos,Nat.totient_prime hp,
      Nat.totient_prime hq] at he
    have h2 : ∃ k : ℕ, 2*(16*t^2) = 2^k := by
      obtain ⟨k,hk⟩ := H'
      exact ⟨k+1,by rw [pow_succ' 2 k,hk]⟩
    have hc : Odd (y+z-1) := ⟨i+j,by omega⟩
    have he' : (y+z-1)*y ≡ (y+z-1)*z [MOD 2*(16*t^2)] := by
      rw [show (y+z-1)*y = y*(y-1)+y*z by rw [show y+z-1 = y-1+z by omega];ring,
        show (y+z-1)*z = z*(z-1)+y*z by rw [show y+z-1 = z-1+y by omega];ring]
      exact he.add_right _
    exact (cancel_odd h2 hc he').eq_of_lt_of_lt (by omega) (by omega)



def pool (m q n : ℕ) := (((Icc 0 m) ×ˢ (Icc 1 m) ×ˢ Icc 1 (3*m))).filter fun u =>
  n ≡ u.1^4 + (u.2.1^2).totient + tri u.2.2 [MOD q] ∧ u.1^4 ≤ m^2

lemma R_eq (d n : ℕ) (A B : Finset Index) :
    R d n A B = (↑(#{p ∈ A ×ˢ B | n ≡ total p.1 p.2 [MOD d]}) : ℤ) := by
  rw [← sum_boole, sum_product]
  rfl

lemma pool_bound {t m : ℕ} (hm : m = 16*t^2) (d n : ℕ) :
    R d n (leftBox (Xs t) m) (rightBox (Ps m) m) ≤ (#(pool m d n):ℤ)*m := by
  rw [R_eq]
  have he : #(pool m d n)*m = #(pool m d n ×ˢ Icc 1 m) := by simp
  norm_cast
  rw [he]
  refine card_le_card_of_injOn (fun p => ((p.1.1,p.2.1,p.1.2+p.2.2),p.2.2)) ?_ ?_
  · rintro ⟨⟨x,a⟩,⟨y,b⟩⟩ h
    obtain ⟨h,hval⟩ := mem_filter.mp h
    simp only [mem_product,leftBox,rightBox,mem_range,mem_Icc] at h
    obtain ⟨⟨hx,ha⟩,hy,hb⟩ := h
    obtain ⟨_,hp,hy'⟩ := prime_mem hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hle : 4*i+1 ≤ 4*t := by rw [mem_range] at hi;omega
    have hle' : 4*t ≤ m := by nlinarith [Nat.le_self_pow (n := 2) (by decide) t]
    have hx4 : (4*i+1)^4 ≤ m^2 := by
      exact (Nat.pow_le_pow_left hle 4).trans_eq (by rw [hm];ring)
    simp only [mem_coe,mem_filter,mem_product,pool,mem_Icc]
    exact ⟨⟨⟨⟨Nat.zero_le _,hle.trans hle'⟩,⟨hp.pos,hy'⟩,by omega,by omega⟩,hval,hx4⟩,hb⟩
  · rintro ⟨⟨x,a⟩,⟨y,b⟩⟩ _ ⟨⟨x',a'⟩,⟨y',b'⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    omega

lemma pool_sound {m q n x y z : ℕ} (hm : 3 ≤ m) (h : (x,y,z) ∈ pool m q n) :
    ∃ v ≤ 7*m^2, n ≡ v [MOD q] ∧ (x,y,z) ∈ reps v := by
  simp only [pool,mem_filter,mem_product,mem_Icc] at h
  rcases h with ⟨⟨_,⟨hy,hy'⟩,hz,hz'⟩,he,hx⟩
  refine ⟨_,?_,he,hy,hz,rfl⟩
  have h1 := (Nat.totient_le _).trans (Nat.pow_le_pow_left hy' 2)
  have h2 : tri z ≤ 5*m^2 := by
      nlinarith only [tri_twice z, Nat.mul_le_mul hz' (Nat.succ_le_succ hz'),
        Nat.mul_le_mul_right m hm]
  omega

lemma high_count {L d r : ℤ} (hd : 0 < d) (hL : 8*d^3 ≤ L)
    (h : (d*r-L)^2 ≤ 2*d^3*L) : 4*d^2 ≤ r := by
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hL
  by_contra! hr
  have h1 := mul_lt_mul_of_pos_left hr hd
  have h2 : 0 < L-2*d*r := by linarith
  have h3 : 0 < L-2*d*r+2*L := by linarith
  nlinarith only [h, mul_le_mul_of_nonneg_right hL hp.le, mul_pos h2 h3]

theorem many_modular {t m q : ℕ} (ht : ∃ k : ℕ, t = 2^k) (hm : m = 16*t^2)
    (hq : ∃ j : ℕ, q = 2^j*m)
    (hlarge : 4*q^3 ≤ t*(m.primeCounting-1)*m^2) (n : ℕ) :
    4*q^2 ≤ #(pool m q n)*m := by
  have hpow : ∃ k : ℕ, m = 2^k := by
    obtain ⟨k,rfl⟩ := ht
    exact ⟨4+k*2,by rw [hm,pow_add,pow_mul]; ring⟩
  have ht' : 0 < t := by obtain ⟨_,rfl⟩ := ht; positivity
  have hm' : 2 ≤ m := by nlinarith [Nat.le_self_pow (n:=2) (by decide) t]
  have hsep : Sep m (Xs t) (Ps m) := hm.symm ▸ box_sep ht
  obtain ⟨j,rfl⟩ := hq
  have hi := iterated_bound hpow hsep j n
  have hvol : 8*(↑(2^j*m : ℕ):ℤ)^3 ≤ volume m (Xs t) (Ps m) := by
    rw [volume, Xs_card, Ps_card hm']
    norm_cast
    nlinarith only [hlarge]
  have h := high_count (by push_cast; positivity) hvol hi
  exact_mod_cast h.trans (pool_bound hm _ n)


end Lift
namespace Products


abbrev Quad := ℕ × ℕ × ℕ × ℕ

def block (L r : ℕ) : Finset Quad :=
  (Icc 1 r ×ˢ Icc 1 (L/r) ×ˢ Icc 1 (L/r)).image fun p =>
    (p.2.1*r,p.1*p.2.2,p.2.1*p.1,r*p.2.2)

def models (L : ℕ) := (Icc 1 L).biUnion (block L)
def flip (v : Quad) : Quad := (v.2.2.1,v.2.2.2,v.1,v.2.1)
def allModels (L : ℕ) := models L ∪ (models L).image flip

lemma block_mem {L g r s u : ℕ} (hg : 0 < g) (hs : 0 < s) (hr : 0 < r)
    (hu : 0 < u) (hle : s ≤ r) (ha : g*r ≤ L) (hd : r*u ≤ L) :
    (g*r,s*u,g*s,r*u) ∈ models L := by
  have hr' := (Nat.le_mul_of_pos_left r hg).trans ha
  refine mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hr'⟩,mem_image.mpr ⟨(s,g,u),?_,rfl⟩⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hs,hle⟩,mem_product.mpr
    ⟨mem_Icc.mpr ⟨hg,(Nat.le_div_iff_mul_le hr).mpr ha⟩,
     mem_Icc.mpr ⟨hu,(Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm])⟩⟩⟩

lemma parametrize {L a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ L) (hb' : b ≤ L) (hc' : c ≤ L) (hd' : d ≤ L) (he : a*b = c*d) :
    (a,b,c,d) ∈ allModels L := by
  let g := a.gcd c
  let r := a/g
  let s := c/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c ha
  have hr : g*r = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have hs : g*s = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have h₁ : 0 < r := Nat.pos_of_mul_pos_left (hr.symm ▸ ha : 0 < g*r)
  have h₂ : 0 < s := Nat.pos_of_mul_pos_left (hs.symm ▸ hc : 0 < g*s)
  have hcop : r.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have hx : r*b = s*d := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rwa [← mul_assoc,← mul_assoc,hr,hs]
  obtain ⟨u,hu⟩ := hcop.symm.dvd_of_dvd_mul_left (show s ∣ r*b from ⟨d,hx⟩)
  have hu' : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hb : 0 < s*u)
  have hd : d = r*u := by
    apply Nat.eq_of_mul_eq_mul_left h₂
    rw [← hx,hu]; ring
  rw [← hr, ← hs, hu, hd]
  rcases le_total s r with h|h
  · exact mem_union_left _ (block_mem hg h₂ h₁ hu' h (hr.trans_le ha') (hd.symm.trans_le hd'))
  · exact mem_union_right _ (mem_image.mpr ⟨_,
      block_mem hg h₁ h₂ hu' h (hs.trans_le hc') (hu.symm.trans_le hb'),rfl⟩)

lemma model_card (L : ℕ) : (#(models L) : ℝ) ≤ (L:ℝ)^2 * harmonic L := by
  have h : #(models L) ≤ ∑ r ∈ Icc 1 L, r*(L/r)*(L/r) := by
    apply card_biUnion_le.trans
    refine sum_le_sum fun r _ => card_image_le.trans ?_
    simp [mul_assoc]
  apply le_trans (Nat.cast_le.mpr h)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum,Nat.cast_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
  have hq : ((L/r:ℕ):ℝ)*r ≤ L := by exact_mod_cast Nat.div_mul_le_self L r
  rw [Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,Nat.cast_mul,← div_eq_mul_inv]
  apply (le_div_iff₀ hr').mpr
  convert! pow_le_pow_left₀ (by positivity) hq 2 using 1
  ring

lemma all_card (L : ℕ) : (#(allModels L) : ℝ) ≤ 2*(L:ℝ)^2 * harmonic L := by
  have h : #(allModels L) ≤ #(models L) + #(models L) :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  apply le_trans (Nat.cast_le.mpr h)
  rw [Nat.cast_add]
  linarith [model_card L]


abbrev Pair := ℕ × ℕ
def P (m : ℕ) := m.primesLE ×ˢ Icc 1 m
def Q (u : Pair) := (u.1^2).totient + tri u.2
def E (m : ℕ) := (P m ×ˢ P m).filter fun w => Q w.1 = Q w.2
def positive (m : ℕ) := (E m).filter fun w => w.1.1 > w.2.1

lemma pair_mem {m y z : ℕ} :
    (y,z) ∈ P m ↔ (y ≤ m ∧ y.Prime) ∧ 1 ≤ z ∧ z ≤ m := by
  simp [P,Nat.mem_primesLE]

lemma pair_twice {m y z : ℕ} (h : (y,z) ∈ P m) :
    2*Q (y,z)+2*y = 2*y^2 + z^2+z := by
  have hp := (pair_mem.mp h).1.2
  simp only [Q,square_weight _ hp.pos,Nat.totient_prime hp]
  have hy := congrArg (fun a => y*a) (Nat.sub_add_cancel hp.pos)
  nlinarith only [tri_twice z,hy]

lemma positive_facts {m y z p q : ℕ} (h : ((y,z),(p,q)) ∈ positive m) :
    z < q ∧ (q-z)*(q+z+1) = 2*(y-p)*(y+p-1) := by
  obtain ⟨h',hlt⟩ := mem_filter.mp h
  obtain ⟨hm,he⟩ := mem_filter.mp h'
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  have hy := pair_twice h1
  have hp := pair_twice h2
  have hp' := (pair_mem.mp h2).1.2.pos
  change p < y at hlt
  change Q (y,z) = Q (p,q) at he
  have h3 : z < q := by
    by_contra! hq
    nlinarith [Nat.pow_le_pow_left hq 2]
  refine ⟨h3,?_⟩
  have h4 : y+p-1+1 = y+p := by omega
  have h5 : y-p+p = y := by omega
  have h6 : q-z+z = q := by omega
  zify [h3.le,hlt.le,show 1 ≤ y+p by omega] at hy hp he ⊢
  nlinarith only [hy,hp,he]

lemma positive_card (m : ℕ) : #(positive m) ≤ #(allModels (2*m)) := by
  refine card_le_card_of_injOn (fun w =>
    (w.2.2-w.1.2,w.2.2+w.1.2+1,2*(w.1.1-w.2.1),w.1.1+w.2.1-1)) ?_ ?_
  · rintro ⟨⟨y,z⟩,⟨p,q⟩⟩ h
    obtain ⟨hz,he⟩ := positive_facts h
    simp only [mem_coe,positive,E,mem_filter,mem_product,pair_mem] at h
    obtain ⟨⟨⟨⟨⟨hy,_⟩,_,hz'⟩,⟨⟨hp,hp'⟩,_,hq⟩⟩,_⟩,hh⟩ := h
    have := hp'.pos
    exact parametrize (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
      (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) he
  · rintro ⟨⟨y,z⟩,⟨p,q⟩⟩ h ⟨⟨a,b⟩,⟨c,d⟩⟩ h' he
    have h₁ := (positive_facts h).1
    have h₂ := (positive_facts h').1
    have h₃ : p < y := (mem_filter.mp h).2
    have h₄ : c < a := (mem_filter.mp h').2
    simp only [Prod.mk.injEq] at he ⊢
    omega

lemma collision_card (m : ℕ) : #(E m) ≤ m^2 + 2*#(allModels (2*m)) := by
  have sub : E m ⊆ ((P m).image fun u => (u,u)) ∪ positive m ∪
      (positive m).image Prod.swap := by
    rintro ⟨⟨y,z⟩,⟨p,q⟩⟩ h
    rcases lt_trichotomy y p with hlt|rfl|hgt
    · refine mem_union_right _ (mem_image.mpr ⟨((p,q),(y,z)),?_,rfl⟩)
      obtain ⟨hu,he⟩ := mem_filter.mp h
      obtain ⟨h₁,h₂⟩ := mem_product.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,he.symm⟩,hlt⟩
    · have he := (mem_filter.mp h).2
      change Q (y,z) = Q (y,q) at he
      simp only [Q,add_right_inj] at he
      have hqz : z = q := by nlinarith [tri_twice z,tri_twice q]
      subst q
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _
        (mem_product.mp (mem_filter.mp h).1).1))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hgt⟩))
  have hP : #(P m) ≤ m^2 := by
    have h : m.primesLE ⊆ Icc 1 m := fun p hp => mem_Icc.mpr
      ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
    rw [P,card_product,sq]
    simpa using Nat.mul_le_mul_right m (card_le_card h)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right card_image_le _) _).trans
  have := positive_card m
  omega


lemma slice_bound (x m : ℕ) (S : Finset ℕ) :
    #{p ∈ P m | value (x,p) ∈ S}^2 ≤ #S*#(E m) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  apply le_trans (b := #S * ∑ i ∈ S, #{u ∈ P m | value (x,u) = i}^2)
  · simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) S 1
      (fun i => #{u ∈ P m | value (x,u) = i})
  apply Nat.mul_le_mul_left
  have he (i : ℕ) :
      #{u ∈ P m | value (x,u) = i}^2 = #{p ∈ E m | value (x,p.1) = i} := by
    rw [sq, ← card_product]
    congr 1
    ext ⟨u,v⟩
    simp only [E,mem_product,mem_filter]
    have heq (w : Pair) : value (x,w) = x^4+Q w := by simp [value,weight,Q,add_assoc]
    rw [heq u,heq v]
    grind
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le ..

lemma whole_bound (t m : ℕ) (S : Finset ℕ) :
    #{u ∈ xs t ×ˢ P m | value u ∈ S}^2 ≤ t^2*#S*#(E m) := by
  let f (x : ℕ) := #{p ∈ P m | value (x,p) ∈ S}
  have he : #{u ∈ xs t ×ˢ P m | value u ∈ S} = ∑ x ∈ xs t, f x := by
    simp only [f,card_filter,sum_product]
  rw [he]
  calc
    _ ≤ t * ∑ x ∈ xs t, f x ^ 2 := by
      simpa [xs_card] using sum_mul_sq_le_sq_mul_sq (R := ℕ) (xs t) 1 f
    _ ≤ t * ∑ _x ∈ xs t, #S * #(E m) :=
      Nat.mul_le_mul_left t (sum_le_sum fun x _ => slice_bound x m S)
    _ = _ := by simp [xs_card];ring

lemma common_lower {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    t*t^2*(t^2).primeCounting ≤
       2*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k} := by
  let B := xs t ×ˢ P (t^2)
  have hB : B ⊆ box t := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have h' := pair_mem.mp hy
    exact box_mem.mpr ⟨mem_Ico.mp hx,⟨h'.1.2.pos,h'.1.1⟩,h'.2⟩
  have hc : #B = t*t^2*(t^2).primeCounting := by
    simp [B,P,xs_card,Nat.primesLE_card_eq_primeCounting]
    ring
  have hlo : #{u ∈ B | value u ∉ abundant t k} ≤ k*(18*t^4) :=
    (card_le_card (filter_subset_filter _ hB)).trans (few_small ht)
  have he : #{u ∈ B | value u ∈ abundant t k} + #{u ∈ B | value u ∉ abundant t k} = #B :=
    card_filter_add_card_filter_not (s := B) (fun u => value u ∈ abundant t k)
  rw [hc] at he
  change _ ≤ 2*#{u ∈ B | value u ∈ abundant t k}
  have hhi := Nat.mul_le_mul_left (t*t^2) hk
  rw [show t*t^2*(36*t*k) = 2*(k*(18*t^4)) by ring] at hhi
  omega

lemma estimate_nat {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    (t^2)^2 * (t^2).primeCounting^2 ≤
      4*#(abundant t k)*((t^2)^2 + 2*#(allModels (2*t^2))) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
  calc
    _ = (t*t^2*(t^2).primeCounting)^2 := by ring
    _ ≤ (2*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k})^2 :=
      Nat.pow_le_pow_left (common_lower ht hk) _
    _ = 4*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k}^2 := by ring
    _ ≤ 4*(t^2 * #(abundant t k) * ((t^2)^2 + 2*#(allModels (2*t^2)))) :=
      Nat.mul_le_mul_left _ ((whole_bound _ _ _).trans (Nat.mul_le_mul_left _ (collision_card _)))
    _ = _ := by ring

theorem log_abundance {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    ((t^2).primeCounting : ℝ)^2 ≤
      4*(#(abundant t k):ℝ)*(17+16*Real.log (2*t^2)) := by
  have h := all_card (2*t^2)
  have h' := harmonic_le_one_add_log (2*t^2)
  have h'' := h.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  have hn := Nat.cast_le (α := ℝ) |>.mpr (estimate_nat ht hk)
  push_cast at hn h''
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((t:ℝ)^2)^2)
  apply hn.trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left h'' (by norm_num : (0:ℝ) ≤ 2)) _) (by positivity))
  exact le_of_eq (by ring)
end Products
namespace Frequencies
open Products
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N] {α β : Type}

noncomputable def phase (k : ZMod N) (x : ℕ) := ZMod.stdAddChar ((x : ZMod N)*k)
noncomputable def wave (A : Finset α) (f : α → ℕ) (k : ZMod N) := ∑ a ∈ A, phase k (f a)

lemma ortho {x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ k : ZMod N, phase k x * conj (phase k y) = if x = y then (N:ℂ) else 0 := by
  simp only [phase, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg,← sub_mul]
  by_cases h : x = y
  · subst y
    simp [AddChar.map_zero_eq_one,ZMod.card]
  · rw [if_neg h]
    have hn : (x:ZMod N) - y ≠ 0 := sub_ne_zero.mpr (fun he =>
      h (((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt hx hy))
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hn)

lemma wave_inner (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ a ∈ A, f a < N) (hg : ∀ b ∈ B, g b < N) :
    ∑ k : ZMod N, wave A f k * conj (wave B g k) =
    (N:ℂ)*#{p ∈ A ×ˢ B | f p.1 = g p.2} := by
  have he (k : ZMod N) : wave A f k * conj (wave B g k) =
      ∑ p ∈ A ×ˢ B, phase k (f p.1) * conj (phase k (g p.2)) := by
    rw [wave,wave,map_sum,sum_mul_sum,sum_product]
  simp_rw [he]
  rw [sum_comm,← sum_boole, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [ortho (hf p.1 (mem_product.mp hp).1) (hg p.2 (mem_product.mp hp).2)]
  split <;> simp

lemma wave_energy (A : Finset α) (f : α → ℕ) (hf : ∀ a ∈ A, f a < N) :
    ∑ k : ZMod N, ‖wave A f k‖^2 = (N:ℝ)*#{p ∈ A ×ˢ A | f p.1 = f p.2} := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  exact wave_inner _ _ _ _ hf hf

noncomputable def quartic (t : ℕ) (k : ZMod N) := wave (xs t) (· ^ 4) k
noncomputable def binary (t : ℕ) (k : ZMod N) := wave (P (t^2)) Q k
noncomputable def term (t : ℕ) (S : Finset ℕ) (k : ZMod N) :=
  quartic t k * binary t k * conj (wave S id k)

lemma full_wave (t : ℕ) (k : ZMod N) :
    quartic t k * binary t k = wave (xs t ×ˢ P (t^2)) value k := by
  rw [quartic,binary,wave,wave,wave,sum_product,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [phase,value,Q,weight,Nat.cast_add,add_mul, AddChar.map_add_eq_mul]
  ring

lemma prime_box {t : ℕ} : xs t ×ˢ P (t^2) ⊆ box t := by
  rintro ⟨x,y,z⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have h' := pair_mem.mp hy
  exact box_mem.mpr ⟨mem_Ico.mp hx,⟨h'.1.2.pos,h'.1.1⟩,h'.2⟩

lemma upper_full {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) :
    (∑ k : ZMod N, term t S k).re ≤ (N:ℝ)*#S := by
  simp_rw [term,full_wave]
  rw [wave_inner _ _ _ id (fun u hu => (box_value (prime_box hu)).2.trans_lt hN) hs]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im, zero_mul,sub_zero]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).2
  · have hm {u : Triple} (hu : u ∈ xs t ×ˢ P (t^2)) : u ∈ reps (value u) := by
      obtain ⟨x,y,z⟩ := u
      obtain ⟨_,hy,hz⟩ := box_mem.mp (prime_box hu)
      exact ⟨hy.1,hz.1,rfl⟩
    rintro ⟨u,i⟩ h ⟨v,j⟩ h' he
    change i = j at he
    subst j
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h'
    obtain ⟨hu,hi⟩ := mem_product.mp h₁
    obtain ⟨hv,_⟩ := mem_product.mp h₃
    change value u = i at h₂
    change value v = i at h₄
    suffices u = v by rw [this]
    by_contra hne
    exact (not_lt.mpr (hbad i hi)) ((Set.one_lt_ncard (reps_finite i)).mpr
      ⟨u,h₂ ▸ hm hu,v,h₄ ▸ hm hv,hne⟩)


lemma binary_energy {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖binary t k‖^2 = (N:ℝ)*#(E (t^2)) := by
  refine wave_energy _ _ ?_
  rintro ⟨y,z⟩ h
  obtain ⟨⟨hy,_⟩,hz,hz'⟩ := pair_mem.mp h
  have h1 := (Nat.totient_le _).trans (Nat.pow_le_pow_left hy 2)
  have h2 : tri z ≤ z^2 := by nlinarith [tri_twice z]
  change (y^2).totient+tri z < N
  nlinarith [Nat.pow_le_pow_left hz' 2]

lemma target_energy {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) :
    ∑ k : ZMod N, ‖wave S id k‖^2 = (N:ℝ)*#S := by
  rw [wave_energy S id hs]
  have h : {p ∈ S ×ˢ S | id p.1 = id p.2} = S.image fun i => (i,i) := by
    ext ⟨i,j⟩
    simp [and_assoc]
    grind
  rw [h,card_image_of_injective _ (fun i j e => congrArg Prod.fst e)]

lemma minor_estimate {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (K : Finset (ZMod N)) {δ : ℝ} (hd : 0 ≤ δ)
    (hk : ∀ k ∈ K, ‖quartic t k‖ ≤ δ) :
    ‖∑ k ∈ K, term t S k‖^2 ≤ δ^2 * ((N:ℝ)*#(E (t^2))) * (N*#S) := by
  have hh : ‖∑ k ∈ K, term t S k‖ ≤ δ * ∑ k : ZMod N, ‖binary t k‖ * ‖wave S id k‖ := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s := K) (by intro; positivity))
    apply sum_le_sum
    intro k h
    rw [term,norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk k h) (by positivity)
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  rw [mul_pow,mul_assoc,← binary_energy hN,← target_energy hs]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem few_exceptions {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    (J : Finset (ZMod N)) {δ H : ℝ} (hd : 0 ≤ δ) (hH : 0 < H)
    (hsmall : ∀ k ∈ Jᶜ, ‖quartic t k‖ ≤ δ)
    (hmain : (N:ℝ)*#S*(1+H) ≤ (∑ k ∈ J, term t S k).re) :
    (#S:ℝ)*H^2 ≤ δ^2 * #(E (t^2)) := by
  have h1 := upper_full hN hs hbad
  rw [← sum_add_sum_compl J, Complex.add_re] at h1
  have h2 := Complex.abs_re_le_norm (∑ k ∈ Jᶜ, term t S k)
  have h3 : (N:ℝ)*#S*H ≤ ‖∑ k ∈ Jᶜ, term t S k‖ := by
    linarith [neg_le_abs (∑ k ∈ Jᶜ, term t S k).re]
  have h4 := (pow_le_pow_left₀ (by positivity) h3 2).trans (minor_estimate hN hs Jᶜ hd hsmall)
  rcases eq_empty_or_nonempty S with rfl | hn
  · simp; positivity
  · have := NeZero.pos N
    have := card_pos.mpr hn
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^2*#S)
    nlinarith only [h4]




lemma phase_add (k : ZMod N) (u v : ℕ) :
    phase k (u+v) = phase k u * phase k v := by
  simp [phase, add_mul, AddChar.map_add_eq_mul]

lemma phase_mul (k : ZMod N) (u v : ℕ) :
    phase k (u*v) = phase k u ^ v := by
  induction v with
  | zero => simp [phase,AddChar.map_zero_eq_one]
  | succ v ih => rw [mul_add,mul_one,phase_add,ih,pow_succ]

lemma phase_norm (k : ZMod N) (u : ℕ) : ‖phase k u‖ = 1 :=
  Circle.norm_coe _

lemma telescoping {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    ‖w^n-1‖ ≤ n*‖w-1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp [norm_pow,hw]

lemma phase_separation {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} (h : n*‖w-1‖ ≤ 1) :
    n*‖w-1‖ ≤ 2*‖w^n-1‖ := by
  have h₁ (i : ℕ) : 2*‖(∑ j ∈ range i, w^j) - (i:ℂ)‖ ≤ i*(i:ℝ)*‖w-1‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, Nat.cast_succ, Nat.cast_succ,
        show (∑ j ∈ range i, w^j) + w^i - (↑i+1) =
          ((∑ j ∈ range i, w^j) - (i:ℂ)) + (w^i-1) by ring]
      nlinarith only [ih, norm_add_le ((∑ j ∈ range i,w^j)-(i:ℂ)) (w^i-1),
        telescoping hw i, norm_nonneg (w-1)]
  have h₂ := norm_sub_norm_le (n:ℂ) (∑ j ∈ range n, w^j)
  rw [Complex.norm_natCast,norm_sub_rev] at h₂
  have h₃ : (n:ℝ) ≤ 2*‖∑ j ∈ range n, w^j‖ := by
    nlinarith only [h₁ n, h₂, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [← geom_sum_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)

lemma close_sub (k : ZMod N) (a b c : ℕ) {ε : ℝ}
    (ha : ‖phase k a - 1‖ ≤ ε) (hb : ‖phase k b - 1‖ ≤ ε) (he : a = b+c) :
    ‖phase k c - 1‖ ≤ 2*ε := by
  calc
    _ = ‖phase k b * (phase k c - 1)‖ := by rw [norm_mul,phase_norm,one_mul]
    _ = ‖(phase k a-1)-(phase k b-1)‖ := by rw [he,phase_add]; ring_nf
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

lemma shifts_intersect {t H v : ℕ} {A : Finset ℕ} (hA : A ⊆ range t)
    (hsize : 2*t < H*#A) (hv : H*v ≤ t) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ l ∈ Icc 1 H, a = b + l*v := by
  by_contra! h
  have hcard : #(range H ×ˢ A) ≤ #(range (2*t)) := by
    refine card_le_card_of_injOn (fun p => p.2 + p.1*v) ?_ ?_
    · rintro ⟨i,a⟩ hi
      obtain ⟨hi',ha⟩ := mem_product.mp hi
      exact mem_range.mpr (show a + i*v < 2*t by
        have := mem_range.mp (hA ha)
        have : i*v ≤ H*v := Nat.mul_le_mul_right v (mem_range.mp hi').le
        omega)
    · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
      obtain ⟨hi',ha⟩ := mem_product.mp hi
      obtain ⟨hj',hb⟩ := mem_product.mp hj
      rw [mem_range] at hi' hj'
      dsimp only at hi' hj' ha hb he
      rcases lt_trichotomy i j with hlt|rfl|hgt
      · have := Nat.mul_le_mul_right v hlt.le
        exact False.elim (h a ha b hb (j-i) (mem_Icc.mpr ⟨by omega,by omega⟩)
          (by rw [Nat.sub_mul];omega))
      · exact Prod.ext rfl (Nat.add_right_cancel he)
      · have := Nat.mul_le_mul_right v hgt.le
        exact False.elim (h b hb a ha (i-j) (mem_Icc.mpr ⟨by omega,by omega⟩)
          (by rw [Nat.sub_mul];omega))
  rw [card_product,card_range,card_range] at hcard
  omega


lemma inverse (k : ZMod N) {t H : ℕ} (hHt : H ≤ t) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    {A : Finset ℕ} (hA : A ⊆ range t)
    (hclose : ∀ a ∈ A, ‖phase k a-1‖ ≤ ε)
    (hsize : 2*t < H*#A) :
    ∃ q ∈ Icc 1 H, (t:ℝ)*‖phase k q-1‖ ≤ 6*H^2*ε := by
  obtain ⟨a,ha,b,hb,q,hq,he⟩ := shifts_intersect hA hsize (show H*1 ≤ t by simpa)
  rw [mul_one] at he
  have hr := close_sub k a b q (hclose a ha) (hclose b hb) he
  refine ⟨q,hq,?_⟩
  let r := ‖phase k q-1‖
  rcases (norm_nonneg (phase k q-1)).eq_or_lt with h|h
  · rw [← h, mul_zero]; positivity
  change 0 < r at h
  change r ≤ _ at hr
  change (t:ℝ)*r ≤ _
  obtain ⟨j,hj,hj'⟩ : ∃ j : ℕ, 4*ε < j*r ∧ j*r ≤ 6*ε := by
    have hex : ∃ i : ℕ, 4*ε < i*r := by
      obtain ⟨i,hi⟩ := exists_nat_gt (4*ε/r)
      exact ⟨i,(div_lt_iff₀ h).mp hi⟩
    refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
    have hpos : 0 < Nat.find hex := by
      have h1 := Nat.find_spec hex
      by_contra! h2
      rw [show Nat.find hex = 0 by omega,Nat.cast_zero,zero_mul] at h1
      linarith
    have h3 := Nat.find_min hex (show Nat.find hex-1 < Nat.find hex by omega)
    rw [Nat.cast_sub hpos,Nat.cast_one] at h3
    linarith
  have hbig : t < H*(q*j) := by
    by_contra! hsmall
    obtain ⟨u,hu,v,hv,l,hl,hv'⟩ := shifts_intersect hA hsize hsmall
    have hc := close_sub k u v _ (hclose u hu) (hclose v hv) hv'
    rw [show l*(q*j) = q*(l*j) by ring,phase_mul] at hc
    have hl₁ : (1:ℝ) ≤ l := by exact_mod_cast (mem_Icc.mp hl).1
    have hl₂ : (l:ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hl).2
    have h₁ : ((↑(l*j : ℕ)):ℝ)*r ≤ 1 := by
      rw [Nat.cast_mul,mul_assoc]
      nlinarith only [hs,mul_le_mul hl₂ hj' (by positivity) (by positivity),
        show 0 ≤ (H:ℝ)*ε by positivity]
    have hlow := phase_separation (phase_norm k q) h₁
    rw [Nat.cast_mul,mul_assoc] at hlow
    change (l:ℝ)*(j*r) ≤ _ at hlow
    nlinarith only [hlow,hc,hj,le_mul_of_one_le_left (by positivity : 0 ≤ (j:ℝ)*r) hl₁]
  have hq' : q ≤ H := (mem_Icc.mp hq).2
  have hbound : (t:ℝ) ≤ H*(H*(j:ℝ)) := by
    exact_mod_cast hbig.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq'))
  nlinarith only [mul_le_mul_of_nonneg_right hbound h.le,
    mul_le_mul_of_nonneg_left hj' (sq_nonneg (H:ℝ))]


noncomputable def mass (k : ZMod N) (t : ℕ) (ε : ℝ) (c : ℕ) : ℕ → ℕ
  | 0 => if ‖phase k c-1‖ ≤ ε then 1 else 0
  | r+1 => ∑ a ∈ range t, mass k t ε (c*a) r

lemma phase_scale (k : ZMod N) (c a : ℕ) : phase ((c:ZMod N)*k) a = phase k (c*a) := by
  unfold phase
  rw [Nat.cast_mul]; congr 1; ring

lemma mass_step (k : ZMod N) (c : ℕ) {t H : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1) (r : ℕ) :
    H*mass k t ε c (r+1) ≤ 2*t^(r+1) +
    H*t*∑ q ∈ Icc 1 H, mass k t (6*H^2*ε/t) (c*q) r := by
  induction r generalizing c with
  | zero =>
    let A := (range t).filter fun a => ‖phase k (c*a)-1‖ ≤ ε
    have hA : A ⊆ range t := filter_subset _ _
    have hcard : mass k t ε c 1 = #A := by simp only [mass,A,card_filter]
    rw [hcard, pow_one]
    by_cases h : H*#A ≤ 2*t
    · omega
    obtain ⟨q,hq,hq'⟩ := inverse ((c : ZMod N)*k) hHt hε hs hA
      (fun a ha => by rw [phase_scale]; exact (mem_filter.mp ha).2) (lt_of_not_ge h)
    rw [phase_scale,mul_comm] at hq'
    have hq'' := (le_div_iff₀ (by positivity : (0:ℝ) < t)).mpr hq'
    have hone : 1 ≤ ∑ q ∈ Icc 1 H, mass k t (6*H^2*ε/t) (c*q) 0 := by
      apply le_trans _ (single_le_sum (f := fun q => mass k t (6*H^2*ε/t) (c*q) 0)
        (fun _ _ => Nat.zero_le _) hq)
      rw [mass,if_pos hq'']
    have hh : #A ≤ t := (card_le_card hA).trans_eq (card_range _)
    exact le_trans (Nat.mul_le_mul_left _ hh)
      (le_trans (Nat.le_mul_of_pos_right _ hone) (Nat.le_add_left _ _))
  | succ r ih =>
    rw [mass,mul_sum]
    apply le_trans (sum_le_sum fun a (_ : a ∈ range t) => ih (c*a))
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum,sum_comm]
    rw [show t*(2*t^(r+1)) = 2*t^(r+1+1) by ring]
    apply le_of_eq
    congr 2
    apply sum_congr rfl
    intro q _
    rw [mass]
    exact sum_congr rfl fun a _ => by rw [show c*a*q = c*q*a by ring]

lemma many_step (k : ZMod N) {c t H r : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    (hbig : 2*(r+1)*t^(r+1) < H*mass k t ε c (r+1)) :
    ∃ q ∈ Icc 1 H, 2*r*t^r < H^2*mass k t (6*H^2*ε/t) (c*q) r := by
  let f := fun q => mass k t (6*H^2*ε/t) (c*q) r
  have h := hbig.trans_le (mass_step k c ht hHt hε hs r)
  by_contra! hh
  have hle : H^2 * (∑ q ∈ Icc 1 H, f q) ≤ H*(2*r*t^r) := by
    rw [mul_sum]
    apply le_trans (sum_le_sum hh)
    simp
  have hp : 0 < H := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (by omega) hbig)
  have h' : H*(∑ q ∈ Icc 1 H, f q) ≤ 2*r*t^r := by
    rw [sq, mul_assoc] at hle
    exact Nat.le_of_mul_le_mul_left hle hp
  change 2*(r+1)*t^(r+1) < 2*t^(r+1)+H*t*(∑ q ∈ Icc 1 H, f q) at h
  rw [pow_succ] at h
  nlinarith only [h,Nat.mul_le_mul_left t h']


def Near (k : ZMod N) (t H : ℕ) : Prop :=
  ∃ q ∈ Icc 1 (24*H^7), (t:ℝ)^4*‖phase k q - 1‖ ≤ 216*(H:ℝ)^15

lemma inverse_three (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (h : ¬ Near k t H) :
    H * mass k t (H/t) 24 3 ≤ 6*t^3 := by
  have hH2 : H ≤ H^2 := Nat.le_self_pow (by decide) H
  have hH4 : H^2 ≤ H^4 := Nat.pow_le_pow_right hH (by decide)
  have ht' : 0 < t := by omega
  have h0 : 0 < (t:ℝ) := by positivity
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h4 : 64*(H:ℝ)^4 ≤ t := by exact_mod_cast ht
  have hs1 : 12*(H:ℝ)*(H/t) ≤ 1 := by
    field_simp
    nlinarith [show (H:ℝ)^2 ≤ (H:ℝ)^4 by exact_mod_cast hH4]
  let ε := (H:ℝ)/t
  let η := 6*(H:ℝ)^2*ε/t
  let θ := 6*(↑(H^2:ℕ):ℝ)^2*η/t
  have hs2 : 12*(↑(H^2:ℕ):ℝ)*η ≤ 1 := by
    unfold η ε
    push_cast
    field_simp
    nlinarith only [pow_le_pow_left₀ (by positivity) h4 2,
      pow_le_pow_right₀ h1 (by decide : 5 ≤ 8),show 0 ≤ (H:ℝ)^5 by positivity]
  have hs3 : 12*(↑(H^4:ℕ):ℝ)*θ ≤ 1 := by
    unfold θ η ε
    push_cast
    field_simp
    nlinarith only [pow_le_pow_left₀ (by positivity) h4 3,
      pow_le_pow_right₀ h1 (by decide : 11 ≤ 12),show 0 ≤ (H:ℝ)^11 by positivity]
  by_contra! hn
  obtain ⟨q,hq,hq'⟩ := many_step k (r := 2) (c := 24) ht' (by omega : H ≤ t)
    (by positivity) hs1 hn
  obtain ⟨u,hu,hu'⟩ := many_step k (r := 1) (c := 24*q) ht' (by omega : H^2 ≤ t)
    (by unfold η ε; positivity) hs2 hq'
  rw [← pow_mul, show 2*2 = 4 by decide] at hu'
  obtain ⟨v,hv,hv'⟩ := many_step k (r := 0) (c := 24*q*u) ht' (by omega : H^4 ≤ t)
    (by unfold θ η ε; positivity) hs3 hu'
  rw [mass] at hv'
  split at hv'
  next hvv =>
    apply h
    refine ⟨24*q*u*v,mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · have := (mem_Icc.mp hq).1
      have := (mem_Icc.mp hu).1
      have := (mem_Icc.mp hv).1
      change 0 < 24*q*u*v
      positivity
    · calc
        _ ≤ 24*H*H^2*H^4 := Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (mem_Icc.mp hq).2) (mem_Icc.mp hu).2) (mem_Icc.mp hv).2
        _ = _ := by ring
    · unfold θ η ε at hvv
      push_cast at hvv
      field_simp at hvv
      linarith only [hvv]
  next => simp at hv'



noncomputable def diff (f : ℕ → ℂ) (h x : ℕ) := f (x+h) * conj (f x)
noncomputable def upper (f : ℕ → ℂ) (m : ℕ) :=
  ∑ h ∈ range m, ∑ x ∈ range (m-h), diff f h x
noncomputable def size (f : ℕ → ℂ) (m : ℕ) := ‖∑ x ∈ range m, f x‖

lemma upper_succ (f : ℕ → ℂ) (m : ℕ) :
    upper f (m+1) = upper f m + f m * conj (∑ x ∈ range (m+1), f x) := by
  have he : ∀ h ∈ range (m+1),
      ∑ x ∈ range (m+1-h), diff f h x =
      (∑ x ∈ range (m-h), diff f h x) + f m * conj (f (m-h)) := by
    intro h hh
    have hl : h ≤ m := Nat.le_of_lt_succ (mem_range.mp hh)
    rw [show m+1-h=m-h+1 by omega,sum_range_succ,diff,Nat.sub_add_cancel hl]
  unfold upper
  rw [sum_congr rfl he, sum_add_distrib,sum_range_succ (fun h => ∑ x ∈ range (m-h), diff f h x),
    Nat.sub_self,range_zero,sum_empty,add_zero,← mul_sum,← map_sum]
  rw [show (∑ h ∈ range (m+1), f (m-h)) = ∑ h ∈ range (m+1), f h from
    (by simpa using sum_range_reflect f (m+1))]

lemma upper_bound (f : ℕ → ℂ) (m : ℕ) : (size f m)^2 ≤ 2*(upper f m).re := by
  unfold size
  rw [Complex.sq_norm]
  induction m with
  | zero => simp [upper]
  | succ m ih =>
    rw [upper_succ,sum_range_succ,add_comm _ (f m),Complex.normSq_add,
      Complex.add_re,map_add,mul_add (f m),Complex.mul_conj,Complex.add_re,Complex.ofReal_re]
    linarith [Complex.normSq_nonneg (f m)]

lemma differencing (f : ℕ → ℂ) {m t : ℕ} (h : m ≤ t) :
    (size f m)^2 ≤ 2 * ∑ a ∈ range t, size (diff f a) (m-a) := by
  apply (upper_bound f m).trans
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold upper
  rw [Complex.re_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun i _ _ => norm_nonneg _))
  exact sum_le_sum fun _ _ => Complex.re_le_norm _

lemma cauchy_range (t : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range t, f i)^2 ≤ t*∑ i ∈ range t, f i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range t) (fun _ => 1) f

lemma diff4 (f : ℕ → ℂ) {t m : ℕ} (h : m ≤ t) :
    (size f m)^4 ≤ 8*t*∑ a ∈ range t, ∑ b ∈ range t,
       size (diff (diff f a) b) (m-a-b) := by
  let g (a : ℕ) := size (diff f a) (m-a)
  let B (a : ℕ) := ∑ b ∈ range t, size (diff (diff f a) b) (m-a-b)
  calc
    _ = (size f m ^ 2)^2 := by ring
    _ ≤ (2 * ∑ a ∈ range t,g a)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (differencing f h) 2
    _ ≤ 4 * (t*∑ a ∈ range t, g a^2) := by nlinarith only [cauchy_range t g]
    _ ≤ 4 * (t*∑ a ∈ range t, 2*B a) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        differencing (diff f a) (show m-a ≤ t by omega)) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_sum]; unfold B;ring

lemma diff8 (f : ℕ → ℂ) (t : ℕ) :
    (size f t)^8 ≤ 128*(t:ℝ)^4*∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (diff (diff (diff f a) b) c) (t-a-b-c) := by
  let g (a : ℕ) := size (diff f a) (t-a)
  let B (a : ℕ) := ∑ b ∈ range t, ∑ c ∈ range t,
       size (diff (diff (diff f a) b) c) (t-a-b-c)
  have h : size f t ^ 4 ≤ 4*t*(∑ a ∈ range t, g a ^ 2) := by
    have hh : size f t ^ 2 ≤ 2*∑ a ∈ range t, g a := differencing f le_rfl
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2,cauchy_range t g]
  calc
    _ = (size f t ^ 4)^2 := by ring
    _ ≤ (4*t*∑ a ∈ range t, g a ^ 2)^2 :=
      pow_le_pow_left₀ (by positivity) h 2
    _ ≤ (4*t)^2*(t*∑ a ∈ range t,g a ^ 4) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (cauchy_range t (fun a => g a ^ 2)).trans
      apply le_of_eq
      congr 1
      apply sum_congr rfl; intro i _; ring
    _ ≤ (4*t)^2*(t*∑ a ∈ range t, 8*t*B a) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        diff4 (diff f a) (show t-a ≤ t by omega)) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_sum]; unfold B; ring


noncomputable def monomial (k : ZMod N) (t i : ℕ) := phase k ((t+i)^4)
noncomputable def third (k : ZMod N) (t a b c : ℕ) :=
  diff (diff (diff (monomial k t) a) b) c

lemma quartic_size (k : ZMod N) (t : ℕ) :
    ‖quartic t k‖ = size (monomial k t) t := by
  rw [quartic,wave,xs,sum_Ico_eq_sum_range,show 2*t-t=t by omega]
  rfl

set_option maxHeartbeats 1000000 in
lemma third_formula (k : ZMod N) (t a b c x : ℕ) :
    third k t a b c x = third k t a b c 0 * phase k (24*a*b*c)^x := by
  rw [← phase_mul]
  simp only [third,diff,monomial,phase,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

lemma third_norm (k : ZMod N) (t a b c x : ℕ) :
    ‖third k t a b c x‖ = 1 := by
  simp only [third,diff,monomial,norm_mul,Complex.norm_conj,phase_norm,mul_one]

lemma linear_sum (k : ZMod N) (t a b c m : ℕ) :
    size (third k t a b c) m * ‖phase k (24*a*b*c)-1‖ ≤ 2 := by
  unfold size
  rw [sum_congr rfl (fun x _ => third_formula k t a b c x)]
  rw [← mul_sum,norm_mul,third_norm,one_mul,← norm_mul,geom_sum_mul]
  simpa [norm_pow,phase_norm,one_add_one_eq_two] using norm_sub_le (phase k (24*a*b*c)^m) 1


lemma linear_pointwise (k : ZMod N) {t : ℕ} (ht : 0 < t) (a b c H : ℕ) :
    H * size (third k t a b c) (t-a-b-c) ≤
      2*t+(H:ℝ)*t*mass k t (H/t) (24*a*b*c) 0 := by
  rw [mass]
  split
  next =>
    have he : size (third k t a b c) (t-a-b-c) ≤ t := by
      apply (norm_sum_le _ _).trans
      simp only [third_norm, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast (show t-a-b-c ≤ t by omega)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H : (0:ℝ) ≤ H),
        (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  next h =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    have h' := (div_lt_iff₀ (by positivity : (0:ℝ) < t)).mp (lt_of_not_ge h)
    have hs : 0 ≤ size (third k t a b c) (t-a-b-c) := norm_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right h'.le hs,
      mul_le_mul_of_nonneg_right (linear_sum k t a b c (t-a-b-c))
        (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

lemma linear_total (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    H * (∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (third k t a b c) (t-a-b-c)) ≤ 8*(t:ℝ)^4 := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  simp_rw [mul_sum]
  apply le_trans (sum_le_sum fun a (_ : a ∈ range t) => sum_le_sum fun b (_ : b ∈ range t) =>
    sum_le_sum fun c (_ : c ∈ range t) => linear_pointwise k ht' a b c H)
  have hc : (H:ℝ)*↑(mass k t (H/t) 24 3) ≤ 6*(t:ℝ)^3 := by
    exact_mod_cast inverse_three k hH ht hn
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  rw [show (∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
      (mass k t (H/t) (24*a*b*c) 0:ℝ)) = ↑(mass k t (H/t) 24 3) by
    rw [mass]; simp only [mass,Nat.cast_sum]]
  nlinarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

theorem weyl_bound (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    (H:ℝ)*‖quartic t k‖^8 ≤ 1024*(t:ℝ)^8 := by
  rw [quartic_size]
  have h := mul_le_mul_of_nonneg_left (diff8 (monomial k t) t)
    (Nat.cast_nonneg H : (0:ℝ) ≤ H)
  have h' := mul_le_mul_of_nonneg_left (linear_total k hH ht hn)
    (by positivity : (0:ℝ) ≤ 128*(t:ℝ)^4)
  unfold third at h'
  nlinarith only [h,h']



noncomputable def arcs (N t H : ℕ) [NeZero N] : Finset (ZMod N) := by
  classical
  exact univ.filter (fun k => Near k t H)

lemma arcs_max {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t) (N : ℕ) [NeZero N] :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
      ∀ k ∈ (arcs N t H)ᶜ, ‖quartic t k‖ ≤ δ := by
  classical
  rcases eq_empty_or_nonempty (arcs N t H)ᶜ with he|he
  · refine ⟨0, le_rfl, ?_,?_⟩
    · simp
    · simp [he]
  obtain ⟨k,hk,hmax⟩ := exists_max_image _ (fun k => ‖quartic t k‖) he
  have h : ¬Near k t H := by simpa [arcs] using hk
  exact ⟨_,norm_nonneg _,weyl_bound k hH ht h,hmax⟩

noncomputable def major (N : ℕ) [NeZero N] (t H n : ℕ) : ℝ :=
  (∑ k ∈ arcs N t H, quartic t k * binary t k * conj (phase k n)).re

lemma major_sum (S : Finset ℕ) (N : ℕ) [NeZero N] (t H : ℕ) :
    ∑ n ∈ S, major N t H n = (∑ k ∈ arcs N t H, term t S k).re := by
  simp only [major,term,wave,map_sum,mul_sum,Complex.re_sum,id_eq]
  exact sum_comm

lemma energy_log (t : ℕ) :
    (#(E (t^2)):ℝ) ≤ (t:ℝ)^4 * (17+16*Real.log (2*t^2)) := by
  have h := all_card (2*t^2)
  have h' := harmonic_le_one_add_log (2*t^2)
  have h'' := h.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  have hn := Nat.cast_le (α := ℝ) |>.mpr (collision_card (t^2))
  push_cast at hn h''
  linarith only [hn,h'']

theorem arc_bound {t H : ℕ} (hN : 18*t^4 < N) (hH : 0 < H) (ht : 64*H^4 ≤ t)
    {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    {B : ℝ} (hB : 0 < B)
    (hmain : ∀ n ∈ S, (N:ℝ)*(1+B) ≤ major N t H n) :
    H*((#S:ℝ)*B^2)^4 ≤ 1024*(t:ℝ)^24*(17+16*Real.log (2*t^2))^4 := by
  obtain ⟨δ,hd,hd',hsmall⟩ := arcs_max hH ht N
  have htot : (N:ℝ)*#S*(1+B) ≤ (∑ k ∈ arcs N t H, term t S k).re := by
    rw [← major_sum]
    have h := sum_le_sum hmain
    rw [sum_const,nsmul_eq_mul] at h
    convert! h using 1
    ring
  have he := few_exceptions hN hs hbad (arcs N t H) hd hB hsmall htot
  calc
    _ ≤ (H:ℝ)*(δ^2 * #(E (t^2)))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4) (by positivity)
    _ = ((H:ℝ)*δ^8)*(#(E (t^2)):ℝ)^4 := by ring
    _ ≤ (1024*(t:ℝ)^8)*((t:ℝ)^4 * (17+16*Real.log (2*t^2)))^4 :=
      mul_le_mul hd' (pow_le_pow_left₀ (by positivity) (energy_log t) 4)
        (by positivity) (by positivity)
    _ = _ := by ring


end Frequencies
namespace LocalCounts

variable {p : ℕ} [hp : Fact p.Prime]

def lines (a b : ZMod p) : Finset (ZMod p) :=
  univ.filter fun l => 2+l^2 ≠ 0 ∧ 2*a+b*l ≠ 0

lemma sq_fibre {s : Finset (ZMod p)} (h : ∀ u ∈ s, ∀ v ∈ s, u^2 = v^2) :
    #s ≤ 2 := by
  rcases eq_empty_or_nonempty s with rfl|⟨u,hu⟩
  · simp
  apply le_trans _ (card_le_two (a := u) (b := -u))
  exact card_le_card fun v hv => by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp (h v hv u hu)

lemma lines_count {a b : ZMod p} (ha : a ≠ 0) (h2 : (2:ZMod p) ≠ 0) :
    p-3 ≤ #(lines a b) := by
  let S := univ.filter fun l : ZMod p => 2+l^2 = 0
  let T := univ.filter fun l : ZMod p => 2*a+b*l = 0
  have hs : #S ≤ 2 := sq_fibre fun _ h _ h' =>
    add_left_cancel ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  have ht : #T ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    have hb : b ≠ 0 := by
      intro hz
      have he := (mem_filter.mp hl).2
      rw [hz,zero_mul,add_zero] at he
      exact mul_ne_zero h2 ha he
    exact mul_left_cancel₀ hb (add_left_cancel
      ((mem_filter.mp hl).2.trans (mem_filter.mp hm).2.symm))
  have he : lines a b = univ \ (S ∪ T) := by ext; simp [lines,S,T]
  have hc := le_card_sdiff (S ∪ T) univ
  rw [card_univ,ZMod.card] at hc
  rw [he]
  have := card_union_le S T
  omega

def conicPts (c : ZMod p) := univ.filter fun w : ZMod p × ZMod p =>
  2*w.1^2+w.2^2 = c

def step (a b l : ZMod p) := -(2*(2*a+b*l))/(2+l^2)

lemma conic_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-3 ≤ #(conicPts c) := by
  obtain ⟨a,b,he,ha,_⟩ := conic h2 h3 c hc
  apply le_trans (lines_count (b := b) ha h2)
  refine card_le_card_of_injOn (fun l => (a+step a b l,b+l*step a b l)) ?_ ?_
  · intro l hl
    obtain ⟨hd,_⟩ := (mem_filter.mp hl).2
    have h : step a b l * (2+l^2) = -(2*(2*a+b*l)) := div_mul_cancel₀ _ hd
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change 2*(a+step a b l)^2+(b+l*step a b l)^2 = c
    linear_combination he + step a b l * h
  · intro l hl m _ h
    obtain ⟨hd,hn⟩ := (mem_filter.mp hl).2
    have hs : step a b l ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2 hn)) hd
    simp only [Prod.mk.injEq,add_right_inj] at h
    apply mul_right_cancel₀ hs
    exact h.2.trans (by rw [h.1])

def goodPts (c : ZMod p) := (conicPts c).filter fun w => w.1 ≠ 0 ∧ w.1 ≠ -1

lemma good_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-7 ≤ #(goodPts c) := by
  let bad := (conicPts c).filter fun w => ¬(w.1 ≠ 0 ∧ w.1 ≠ -1)
  have hu : #bad ≤ 2*#({0,-1} : Finset (ZMod p)) := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
    · intro w hw
      have := (mem_filter.mp hw).2; simp; tauto
    intro t _
    let s := univ.filter fun u : ZMod p => 2*t^2+u^2 = c
    apply le_trans _ (sq_fibre (s := s) fun _ h _ h' =>
      add_left_cancel ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [mem_coe,mem_filter,bad,conicPts] at h
      obtain ⟨⟨⟨_,he⟩,_⟩,rfl⟩ := h
      exact mem_filter.mpr ⟨mem_univ _,he⟩
    · exact fun _ h _ h' he => Prod.ext
        ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm) he
  have he : #(goodPts c)+#bad = #(conicPts c) := card_filter_add_card_filter_not _
  have := conic_count c hc h2 h3
  have := card_le_two (a := (0:ZMod p)) (b := -1)
  omega


def C (n : ℕ) (x : ZMod p) := 8*((n:ZMod p)-x^4)+3
def goodX (p n : ℕ) [Fact p.Prime] := univ.filter fun x : ZMod p => C n x ≠ 0

lemma goodX_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) : p-4 ≤ #(goodX p n) := by
  let bad := univ.filter fun x : ZMod p => ¬C n x ≠ 0
  have hh : #(bad.image (fun x => x^2)) ≤ 2 := by
    apply sq_fibre
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have he := (not_not.mp (mem_filter.mp hx).2).trans (not_not.mp (mem_filter.mp hy).2).symm
    unfold C at he
    apply mul_left_cancel₀ (pow_ne_zero 3 h2)
    linear_combination -he
  have hu := card_le_mul_card_image (f := fun x => x^2) bad 2 (by
    intro u _
    exact sq_fibre fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  have he : #(goodX p n)+#bad = #(univ : Finset (ZMod p)) :=
    card_filter_add_card_filter_not _
  rw [card_univ,ZMod.card] at he
  omega

def OK (n m : ℕ) (u : Triple) : Prop :=
  form u.1 u.2.1 u.2.2 ≡ 2*n [MOD m] ∧ (u.2.1+1).Coprime m ∧ (2*u.2.1+1).Coprime m

instance (n m : ℕ) : DecidablePred (OK n m) := fun u => by unfold OK; infer_instance

def loc (n m : ℕ) := (range m ×ˢ range m ×ˢ range m).filter (OK n m)

lemma loc_mem {n m x b z : ℕ} : (x,b,z) ∈ loc n m ↔
    (x < m ∧ b < m ∧ z < m) ∧ OK n m (x,b,z) := by
  simp [loc]

lemma to_loc {n : ℕ} (x t u : ZMod p) (h : (t,u) ∈ goodPts (C n x))
    (h2 : (2:ZMod p) ≠ 0) :
    (x.val,((t-1)/2).val,((u-1)/2).val) ∈ loc n p := by
  have he := (mem_filter.mp (mem_filter.mp h).1).2
  obtain ⟨ht,ht'⟩ := (mem_filter.mp h).2
  let b := (t-1)/2
  let z := (u-1)/2
  have hb : 2*b+1 = t := by unfold b; field_simp; ring
  have hz : 2*z+1 = u := by unfold z; field_simp; ring
  apply loc_mem.mpr
  refine ⟨⟨x.val_lt,b.val_lt,z.val_lt⟩,?_,?_,?_⟩
  · change form x.val b.val z.val ≡ 2*n [MOD p]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    unfold form
    push_cast
    simp only [ZMod.natCast_zmod_val]
    change 2*t^2+u^2 = 8*((n:ZMod p)-x^4)+3 at he
    rw [← hb, ← hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    linear_combination he
  · change (b.val+1).Coprime p
    apply (ZMod.isUnit_iff_coprime ..).mp
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
    intro h
    apply ht'
    linear_combination 2*h - hb
  · change (2*b.val+1).Coprime p
    apply (ZMod.isUnit_iff_coprime ..).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val,hb,isUnit_iff_ne_zero] using (show t ≠ 0 from ht)

lemma prime_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) (h3 : (3:ZMod p) ≠ 0) :
    (p-4)*(p-7) ≤ #(loc n p) := by
  let S := (goodX p n).sigma fun x => goodPts (C n x)
  have h : (p-4)*(p-7) ≤ #S := by
    rw [show #S = ∑ x ∈ goodX p n, #(goodPts (C n x)) from card_sigma ..]
    have hsum : ∑ _x ∈ goodX p n, (p-7) ≤ ∑ x ∈ goodX p n, #(goodPts (C n x)) :=
      sum_le_sum fun x hx => good_count _ (mem_filter.mp hx).2 h2 h3
    rw [sum_const,smul_eq_mul] at hsum
    exact (Nat.mul_le_mul_right _ (goodX_count n h2)).trans hsum
  apply h.trans
  refine card_le_card_of_injOn (fun w => (w.1.val,((w.2.1-1)/2).val,((w.2.2-1)/2).val)) ?_ ?_
  · intro w hw
    exact to_loc _ _ _ (mem_sigma.mp hw).2 h2
  · rintro ⟨x,t,u⟩ _ ⟨y,v,w⟩ _ he
    simp only [Prod.mk.injEq, (ZMod.val_injective p).eq_iff, div_left_inj' h2,sub_left_inj] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    rfl


lemma ok_congr {n m x b z x' b' z' : ℕ} (h : OK n m (x,b,z))
    (hx : x' ≡ x [MOD m]) (hb : b' ≡ b [MOD m]) (hz : z' ≡ z [MOD m]) :
    OK n m (x',b',z') :=
  ⟨(form_congr hx hb hz).trans h.1,coprime_congr (hb.add_right 1) h.2.1,
    coprime_congr ((hb.mul_left 2).add_right 1) h.2.2⟩

def red (m : ℕ) (u : Triple) : Triple := (u.1%m,u.2.1%m,u.2.2%m)

lemma red_mem {m n x b z : ℕ} (hm : 0 < m) (h : OK n m (x,b,z)) :
    red m (x,b,z) ∈ loc n m :=
  loc_mem.mpr ⟨⟨Nat.mod_lt _ hm,Nat.mod_lt _ hm,Nat.mod_lt _ hm⟩,
    ok_congr h (Nat.mod_modEq ..) (Nat.mod_modEq ..) (Nat.mod_modEq ..)⟩

lemma count_pos {m : ℕ} (n : ℕ) (hm : 0 < m) : 1 ≤ #(loc n m) := by
  obtain ⟨x,b,z,h⟩ := local_all n m hm.ne'
  exact card_pos.mpr ⟨_, red_mem (x := x) (b := b) (z := z) hm h⟩

lemma extend {n m p x b z : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : OK n m (x,b,z)) :
    ∃ u v : ℕ, (if p = 2 then u else v) = 0 ∧
      OK n (m*p) (x,b+m*u,z+m*v) := by
  change form x b z ≡ 2*n [MOD m] ∧ (b+1).Coprime m ∧ (2*b+1).Coprime m at h
  obtain ⟨hf,hb,hb'⟩ := h
  have h₁ := hb.of_dvd_right hm
  have h₂ := hb'.of_dvd_right hm
  by_cases hp2 : p = 2
  · subst p
    have hd : (2*z+1).Coprime 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    obtain ⟨k,hk⟩ := lift_linear (by decide) hd hf
    refine ⟨0,k,by simp,?_⟩
    rw [mul_zero,add_zero]
    refine ⟨?_,hb.mul_right h₁,hb'.mul_right h₂⟩
    change form x b (z+m*k) ≡ 2*n [MOD m*2]
    rw [show form x b (z+m*k) = form x b z + m*k*(2*z+1) + m^2*k^2 by unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk
  · have hd : (2*(2*b+1)).Coprime p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).mul_left h₂
    obtain ⟨k,hk⟩ := lift_linear hp.ne_zero hd hf
    have hbk : b+m*k ≡ b [MOD m] := by simp [Nat.ModEq]
    have h1 := coprime_congr (hbk.add_right 1) hb
    have h2 := coprime_congr ((hbk.mul_left 2).add_right 1) hb'
    refine ⟨k,0,if_neg hp2,?_⟩
    rw [mul_zero,add_zero]
    refine ⟨?_,h1.mul_right (h1.of_dvd_right hm),h2.mul_right (h2.of_dvd_right hm)⟩
    change form x (b+m*k) z ≡ 2*n [MOD m*p]
    rw [show form x (b+m*k) z = form x b z + m*k*(2*(2*b+1)) + m^2*(2*k^2) by
      unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk

lemma digit {x m p i : ℕ} (hx : x < m) (hi : i < p) :
    (x+m*i)%(m*p)/m = i := by
  have hm : 0 < m := by omega
  have hlt : x+m*i < m*p := by
    have h := Nat.mul_le_mul_left m (show i+1 ≤ p from hi)
    rw [mul_add,mul_one] at h
    omega
  rw [Nat.mod_eq_of_lt hlt,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hx,zero_add]

lemma residue {x m : ℕ} (p i j : ℕ) (hx : x < m) :
    ((x+m*i+m*j)%(m*p))%m = x := by
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  simp [Nat.mod_eq_of_lt hx]

lemma lift_count {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m) (hm' : 0 < m) :
    #(loc n m)*p^2 ≤ #(loc n (m*p)) := by
  rw [show #(loc n m)*p^2 = #(loc n m ×ˢ range p ×ˢ range p) by
    rw [card_product,card_product,card_range,sq]]
  refine card_le_card_of_surjOn (fun u => (red m u, u.1 / m,
    (if p = 2 then u.2.1 else u.2.2) / m)) ?_
  rintro ⟨⟨x,b,z⟩,i,j⟩ h
  simp only [mem_coe,mem_product,mem_range,loc_mem] at h
  obtain ⟨⟨⟨hx,hb,hz⟩,hok⟩,hi,hj⟩ := h
  have hh : OK n m (x+m*i,b+m*j,z+m*j) :=
    ok_congr hok (by simp [Nat.ModEq]) (by simp [Nat.ModEq]) (by simp [Nat.ModEq])
  obtain ⟨u,v,h0,huv⟩ := extend hp hm hh
  refine ⟨_,red_mem (Nat.mul_pos hm' hp.pos) huv,?_⟩
  simp only [red,Prod.mk.injEq, digit hx hi,residue _ _ _ hb,residue _ _ _ hz]
  have hred : (x+m*i)%(m*p)%m = x := by
    simpa using residue p i 0 hx
  rw [hred]
  split <;> rename_i hp2
  · simp only [if_pos hp2] at h0
    simp [h0,digit hb hj]
  · simp only [if_neg hp2] at h0
    simp [h0,digit hz hj]


lemma red_crt {a b x y : ℕ} (h : a.Coprime b) (hx : x < a) (hy : y < b) :
    ∃ k, k ≡ x [MOD a] ∧ k ≡ y [MOD b] ∧
      k%(a*b)%a = x ∧ k%(a*b)%b = y := by
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder h x y
  refine ⟨k,hk,hk',?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    exact (show k%a = x%a from hk).trans (Nat.mod_eq_of_lt hx)
  · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
    exact (show k%b = y%b from hk').trans (Nat.mod_eq_of_lt hy)

lemma crt_count {a b n : ℕ} (h : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    #(loc n a)*#(loc n b) ≤ #(loc n (a*b)) := by
  rw [← card_product]
  refine card_le_card_of_surjOn (fun u => (red a u,red b u)) ?_
  rintro ⟨⟨x,y,z⟩,⟨x',y',z'⟩⟩ hm
  simp only [mem_coe,mem_product,loc_mem] at hm
  obtain ⟨⟨⟨hx,hy,hz⟩,hu⟩,⟨hx',hy',hz'⟩,hv⟩ := hm
  obtain ⟨X,h₁,h₁',hx1,hx2⟩ := red_crt h hx hx'
  obtain ⟨Y,h₂,h₂',hy1,hy2⟩ := red_crt h hy hy'
  obtain ⟨Z,h₃,h₃',hz1,hz2⟩ := red_crt h hz hz'
  have A := ok_congr hu h₁ h₂ h₃
  have B := ok_congr hv h₁' h₂' h₃'
  have H : OK n (a*b) (X,Y,Z) :=
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨A.1,B.1⟩,A.2.1.mul_right B.2.1,
      A.2.2.mul_right B.2.2⟩
  exact ⟨_,red_mem (Nat.mul_pos ha hb) H,by simp [red,hx1,hx2,hy1,hy2,hz1,hz2]⟩

lemma power_linear (a r : ℕ) : a^r*(a+(r+1)) ≤ (a+1)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ a^r * (a+(r+1)) * (a+1) := by
        rw [show a^(r+1)=a^r*a by ring, mul_assoc,mul_assoc]
        apply Nat.mul_le_mul_left
        nlinarith
      _ ≤ _ := by rw [pow_succ (a+1) (r+1)];exact Nat.mul_le_mul_right _ ih

lemma small_power (p : ℕ) (hp : 1 ≤ p) (hu : p ≤ 10) :
    p^2*(p-1)^48 ≤ p^48 := by
  interval_cases p <;> decide

lemma large_power (p : ℕ) (hp : 10 < p) :
    p*(p-1)^24 ≤ (p-7)*p^24 := by
  have h : (p-1)^24*(p+23) ≤ p^24*(p-1) := by
    have h' := Nat.mul_le_mul_right (p-1) (power_linear (p-1) 23)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h'
    rw [show p+23 = p-1+(23+1) by omega]
    convert! h' using 1
    ring
  have h' : p*(p-1) ≤ (p-7)*(p+23) := by
    zify [show 1 ≤ p by omega,show 7 ≤ p by omega]
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p+23)
  nlinarith only [Nat.mul_le_mul_left p h, Nat.mul_le_mul_right (p^24) h']

lemma prime_density (p n : ℕ) (hp : p.Prime) :
    p^2*p.totient^48 ≤ #(loc n p)*p^48 := by
  rw [Nat.totient_prime hp]
  by_cases h : p ≤ 10
  · exact (small_power p hp.pos h).trans (Nat.le_mul_of_pos_left _ (count_pos n hp.pos))
  have : Fact p.Prime := ⟨hp⟩
  have h₂ : (2:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h₃ : (3:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  calc
    _ = (p*(p-1)^24)^2 := by ring
    _ ≤ ((p-7)*p^24)^2 := Nat.pow_le_pow_left (large_power p (by omega)) _
    _ = ((p-7)*(p-7))*p^48 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (show p-7 ≤ p-4 by omega)).trans
      (prime_count n h₂ h₃))


lemma prime_power_density (p n j : ℕ) (hp : p.Prime) :
    (p^(j+1))^2*(p^(j+1)).totient^48 ≤ #(loc n (p^(j+1)))*(p^(j+1))^48 := by
  induction j with
  | zero => simpa using prime_density p n hp
  | succ j ih =>
    let m := p^(j+1)
    have hd : p ∣ m := dvd_pow_self p (by omega)
    have hcount := lift_count (n := n) hp hd (pow_pos hp.pos _)
    rw [pow_succ p (j+1)]
    change (m*p)^2*(m*p).totient^48 ≤ #(loc n (m*p))*(m*p)^48
    have hf : (m*p).totient = p*m.totient := by
      rw [mul_comm m p, Nat.totient_mul_of_prime_of_dvd hp hd]
    rw [hf]
    calc
      _ = m^2*m.totient^48*(p^2*p^48) := by ring
      _ ≤ #(loc n m)*m^48*(p^2*p^48) := Nat.mul_le_mul_right _ ih
      _ = #(loc n m)*p^2*(m*p)^48 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hcount

theorem uniform_density (m n : ℕ) (hm : 0 < m) :
    m^2*m.totient^48 ≤ #(loc n m)*m^48 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simpa using count_pos n (show 0 < 1 by decide)
  | prime_pow p j hp hj =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact prime_power_density p n i hp
  | coprime a b ha hb hab iha ihb =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [Nat.totient_mul hab]
    calc
      _ = a^2*a.totient^48*(b^2*b.totient^48) := by ring
      _ ≤ #(loc n a)*a^48*(#(loc n b)*b^48) := Nat.mul_le_mul (iha ha') (ihb hb')
      _ = #(loc n a)*#(loc n b)*(a*b)^48 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (crt_count hab ha' hb')

end LocalCounts
namespace Averages
open Products LocalCounts

lemma fourth_steps {d u t : ℕ} (hd : d ≤ u) (hu : u ≤ 2*t) :
    u^4 ≤ d^4 + 32*t^3*(u-d) := by
  induction u,hd using Nat.le_induction with
  | base => simp
  | succ u hd ih =>
    have h := ih (by omega)
    have hs : (u+1)^4 ≤ u^4 + 4*(u+1)^3 := by nlinarith [Nat.zero_le (u^2)]
    rw [Nat.succ_sub hd,Nat.mul_succ]
    nlinarith only [h, hs, Nat.pow_le_pow_left hu 3]

lemma find_band {t n Q M R : ℕ} (hl : 2*t^4 ≤ n) (hu : n+R < (2*t)^4)
    (hq : Q ≤ t^4) (hM : 32*t^3*M ≤ R) :
    ∃ d, ∀ x, d < x → x ≤ d+M → x ∈ xs t ∧ n < x^4+Q ∧ x^4+Q ≤ n+R := by
  obtain ⟨d,hd,h₁,h₂⟩ := floor_aux (· ^ 4) (by decide)
    (fun i => Nat.pow_lt_pow_left (Nat.lt_succ_self i) (by decide))
    (n-Q) (2*t) (by omega)
  have htd : t ≤ d := by
    by_contra! h
    have := Nat.pow_le_pow_left (show d+1 ≤ t from h) 4
    omega
  have good (u : ℕ) (h : d ≤ u) (h' : u ≤ d+M) (hu' : u ≤ 2*t) :
      u^4+Q ≤ n+R := by
    have := fourth_steps h hu'
    have := Nat.mul_le_mul_left (32*t^3) (show u-d ≤ M by omega)
    omega
  have hm : d+M < 2*t := by
    by_contra! h
    have := good _ hd h le_rfl
    omega
  refine ⟨d,fun x hx hx' => ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_,good _ hx.le hx' (by omega)⟩⟩
  have := Nat.pow_le_pow_left (show d+1 ≤ x from hx) 4
  omega


lemma many_fibres {α β : Type} [DecidableEq β] {s : Finset α} (f : α → β)
    (b : Finset β) (k : ℕ) (hk : ∀ j ∈ b, k ≤ #{i ∈ s | f i = j}) :
    #b * k ≤ #s := by
  calc
    _ = ∑ _ ∈ b, k := by simp
    _ ≤ ∑ j ∈ b, #{i ∈ s | f i = j} := sum_le_sum hk
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter];exact card_filter_le ..

lemma count_class {α : Type} {m r : ℕ} (hr : r < m) (d X : ℕ)
    (s : Finset α) (f : ℕ → α) (hf : Function.Injective f)
    (h : ∀ x, d < x → x ≤ d+m*X → x%m = r → f x ∈ s) :
    X ≤ #s := by
  have hm : 0 < m := by omega
  have : ∃ u, d < u ∧ u ≤ d+m ∧ u%m = r := by
    have hd := Nat.mod_add_div d m
    have hd' := Nat.mod_lt d hm
    by_cases ht : d%m < r
    · exact ⟨r + m*(d/m), by omega,by omega,by simp [Nat.mod_eq_of_lt hr]⟩
    · refine ⟨r + m*(d/m+1),?_,?_,by simp [Nat.mod_eq_of_lt hr]⟩ <;>
        rw [Nat.mul_succ] <;> omega
  obtain ⟨u,hu,hu',he⟩ := this
  rw [← card_range X]
  refine card_le_card_of_injOn (fun i => f (u+m*i)) ?_ ?_
  · intro i hi
    have h' := Nat.mul_le_mul_left m (show i+1 ≤ X from mem_range.mp hi)
    rw [Nat.mul_succ] at h'
    exact h _ (by omega) (by omega) (by simp [he])
  · exact fun i _ j _ he' => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (hf he'))

def pool (t w n L : ℕ) := (xs t ×ˢ P (t^2)).filter fun u =>
  n < value u ∧ value u ≤ n+L*w ∧ value u ≡ n [MOD w]

def ap (t m b : ℕ) := (t^2/4).primesLE.filter fun y => y ≡ b+1 [MOD m]


def label (m : ℕ) (u : Triple) := red m (u.1,u.2.1-1,u.2.2)

lemma label_prime {y m b : ℕ} (hy : y.Prime) (hb : b < m)
    (he : y ≡ b+1 [MOD m]) : (y-1)%m = b := by
  have : y-1 ≡ b [MOD m] := Nat.ModEq.add_right_cancel' 1
    (by rw [Nat.sub_add_cancel hy.pos]; exact he)
  exact Eq.trans this (Nat.mod_eq_of_lt hb)

lemma pool_mem {t w n L x y z : ℕ} (hx : x ∈ xs t) (hp : (y,z) ∈ P (t^2))
    (ho : OK n (2*w) (label (2*w) (x,y,z))) (hl : n < x^4+Q (y,z))
    (hu : x^4+Q (y,z) ≤ n+L*w) :
    (x,y,z) ∈ pool t w n L := by
  have he : value (x,y,z) = x^4+Q (y,z) := by simp [value,weight,Q,add_assoc]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hp⟩,he ▸ ?_⟩
  have h := ok_congr (x' := x) (b' := y-1) (z' := z) ho
    (Nat.mod_modEq ..).symm (Nat.mod_modEq ..).symm (Nat.mod_modEq ..).symm
  refine ⟨hl,hu, Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) ?_⟩
  have hy := (pair_mem.mp hp).1.2.pos
  rw [show 2*(x^4+Q (y,z)) = form x (y-1) z by
    unfold form
    rw [Nat.sub_add_cancel hy]
    nlinarith only [pair_twice hp, congrArg (y*·) (Nat.sub_add_cancel hy)]]
  exact h.1

lemma small_pair {y z t : ℕ} (hy : 4*y ≤ t^2) (hz : 4*z ≤ t^2) (h : 0 < z) :
    Q (y,z) ≤ t^4 := by
  have ht : tri z ≤ z^2 := by nlinarith [tri_twice z]
  change (y^2).totient + tri z ≤ t^4
  nlinarith only [Nat.totient_le (y^2), ht, Nat.pow_le_pow_left hy 2, Nat.pow_le_pow_left hz 2]


theorem pool_bound {t w n L X Z A : ℕ} (hl : 2*t^4 ≤ n) (hu : n+L*w < (2*t)^4)
    (hp : ∀ b < 2*w, (b+1).Coprime (2*w) → A ≤ #(ap t (2*w) b))
    (hz : 4*(2*w*Z) ≤ t^2) (hx : 32*t^3*(2*w*X) ≤ L*w) :
    #(loc n (2*w)) * (A*Z*X) ≤ #(pool t w n L) := by
  apply many_fibres (label (2*w))
  rintro ⟨r,b,s⟩ ho
  obtain ⟨⟨hr,hb,hs⟩,ho'⟩ := loc_mem.mp ho
  let zz := (Icc 1 (2*w*Z)).filter fun z => z%(2*w) = s
  have hzz : Z ≤ #zz := by
    apply count_class hs 0 Z zz id Function.injective_id
    intro z h₁ h₂ h₃
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,show z ≤ 2*w*Z by omega⟩,h₃⟩
  let pairs := ap t (2*w) b ×ˢ zz
  have hc : A*Z ≤ #pairs := by
    rw [show #pairs = _ from card_product ..]
    exact Nat.mul_le_mul (hp b hb ho'.2.1) hzz
  refine (Nat.mul_le_mul_right X hc).trans (many_fibres Prod.snd pairs X ?_)
  rintro ⟨y,z⟩ hyz
  obtain ⟨hy,hz'⟩ := mem_product.mp hyz
  obtain ⟨hy,hey⟩ := mem_filter.mp hy
  obtain ⟨hy,hpy⟩ := Nat.mem_primesLE.mp hy
  obtain ⟨hz',hez⟩ := mem_filter.mp hz'
  obtain ⟨hz₁,hz₂⟩ := mem_Icc.mp hz'
  have hz₄ : 4*z ≤ t^2 := by omega
  have hq := small_pair (y := y) (by omega) hz₄ hz₁
  obtain ⟨d,hd⟩ := find_band hl hu hq hx
  apply count_class hr d X _ (fun i => (i,y,z)) (by intro i j h; exact congrArg Prod.fst h)
  intro i hi hi' hir
  have ht : label (2*w) (i,y,z) = (r,b,s) := by
    simp only [label,red,hir,hez,label_prime hpy hb hey]
  obtain ⟨hm,hl',hu'⟩ := hd i hi hi'
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨pool_mem hm
    (pair_mem.mpr ⟨⟨by omega,hpy⟩,hz₁,by omega⟩) (ht.symm ▸ ho') hl' hu',ht⟩,rfl⟩


def count (t n : ℕ) := #{u ∈ xs t ×ˢ P (t^2) | value u = n}

lemma count_le (t n : ℕ) : count t n ≤ a n := by
  rw [count,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (reps_finite n)
  rintro ⟨x,y,z⟩ hu
  obtain ⟨hm,hv⟩ := mem_filter.mp hu
  obtain ⟨hy,hz⟩ := pair_mem.mp (mem_product.mp hm).2
  exact ⟨hy.2.pos,hz.1,hv⟩

lemma pool_sum {w : ℕ} (hw : 0 < w) (t n L : ℕ) :
    #(pool t w n L) = ∑ j ∈ Icc 1 L, count t (n+j*w) := by
  let f := fun j => n+j*w
  have hf : Function.Injective f := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hw (Nat.add_left_cancel he)
  have he : pool t w n L = (xs t ×ˢ P (t^2)).filter fun u => value u ∈ (Icc 1 L).image f := by
    ext u
    simp only [pool, mem_filter,mem_image,mem_Icc,f]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h₁.le).mp h₃.symm
      rw [mul_comm] at hj
      refine ⟨j,⟨?_,le_of_mul_le_mul_right (by omega : j*w ≤ L*w) hw⟩,by omega⟩
      by_contra! h
      rw [show j = 0 by omega, zero_mul] at hj
      omega
    · rintro ⟨j,⟨hj,hj'⟩,he⟩
      rw [← he]
      exact ⟨by have : 0 < j*w := by positivity
                omega, Nat.add_le_add_left (Nat.mul_le_mul_right w hj') _, by simp [Nat.ModEq]⟩
  rw [he, ← sum_card_fiberwise_eq_card_filter, sum_image hf.injOn]
  rfl


def amin (t m : ℕ) := ((range (m+1)).image fun b =>
  if (b+1).Coprime m then #(ap t m b) else #(ap t m 0)).min' (by simp)

lemma amin_le {b m : ℕ} (t : ℕ) (hb : b < m) (hc : (b+1).Coprime m) :
    amin t m ≤ #(ap t m b) := by
  apply min'_le
  exact mem_image.mpr ⟨b,mem_range.mpr (by omega), by simp [hc]⟩

open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Topology

lemma amin_attained (t m : ℕ) : ∃ b ∈ range (m+1), (b+1).Coprime m ∧
    amin t m = #(ap t m b) := by
  have hm : amin t m ∈ (range (m+1)).image (fun b =>
      if (b+1).Coprime m then #(ap t m b) else #(ap t m 0)) := min'_mem _ _
  obtain ⟨b,hb,he⟩ := mem_image.mp hm
  split_ifs at he with hc
  · exact ⟨b,hb,hc,he.symm⟩
  · exact ⟨0,by simp,by simp,he.symm⟩

open OMAPNT

lemma ap_bound (u m b : ℕ) :
    psiAP ((b+1:ℕ) : ZMod m) u - (Chebyshev.psi u - Chebyshev.theta u) ≤
      (#{p ∈ u.primesLE | p ≡ b+1 [MOD m]}:ℝ)*Real.log u := by
  rw [psiAP,Icc_one_eq_Ioc_zero,Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast,
    sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  have he : {p ∈ u.primesLE | p ≡ b+1 [MOD m]} =
      {p ∈ Ioc 0 u | p.Prime ∧ p ≡ b+1 [MOD m]} := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.2.pos,h.1.1⟩,h.1.2,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2.2⟩⟩
  rw [he,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_le_sum
  intro i hi
  have h := residueClass_le ((b+1:ℕ) : ZMod m) i
  by_cases hp : i.Prime
  · rw [if_pos hp,← vonMangoldt_apply_prime hp,sub_self,sub_zero]
    by_cases hc : i ≡ b+1 [MOD m]
    · rw [if_pos ⟨hp,hc⟩]
      exact h.trans ((vonMangoldt_apply_prime hp).le.trans (Real.log_le_log
        (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (mem_Ioc.mp hi).2)))
    · rw [if_neg (by tauto : ¬(i.Prime ∧ i ≡ b+1 [MOD m]))]
      exact (Set.indicator_of_notMem (s := {i : ℕ | (i:ZMod m) = ((b+1:ℕ):ZMod m)})
        (fun h => hc ((ZMod.natCast_eq_natCast_iff ..).mp h)) _).le
  · simp only [hp, false_and, if_false,sub_zero,sub_nonpos]
    exact h


lemma eventual_class {m b : ℕ} [NeZero m] (hb : (b+1).Coprime m) :
    ∀ᶠ u : ℕ in atTop, (u:ℝ) ≤ 2*m.totient*
      #{p ∈ u.primesLE | p ≡ b+1 [MOD m]}*Real.log u := by
  have h := (tendsto_psiAP ((b+1:ℕ):ZMod m) ((ZMod.isUnit_iff_coprime ..).mpr hb)).sub
    (tendsto_psi_div.sub tendsto_theta_div)
  have hφ : (0:ℝ) < m.totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  simp only [sub_self,sub_zero] at h
  have he := (h.comp tendsto_natCast_atTop_atTop).eventually
    (lt_mem_nhds (show 1/(2*(m.totient:ℝ)) < (m.totient:ℝ)⁻¹ by
      rw [← one_div]; exact one_div_lt_one_div_of_lt hφ (by linarith)))
  filter_upwards [he,eventually_gt_atTop 0] with u hu hu'
  simp only [Function.comp_apply,← sub_div] at hu
  have h' := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hu
  nlinarith only [h',mul_le_mul_of_nonneg_right (ap_bound u m b) hφ.le]

lemma amin_growth (m : ℕ) [NeZero m] :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^2 ≤ 32*m.totient*amin t m*Real.log t := by
  have he : ∀ᶠ u : ℕ in atTop, ∀ b ∈ range (m+1), (b+1).Coprime m →
      (u:ℝ) ≤ 2*m.totient*#{p ∈ u.primesLE | p ≡ b+1 [MOD m]}*Real.log u := by
    rw [eventually_all_finset]
    intro b _
    by_cases hb : (b+1).Coprime m
    · exact (eventual_class hb).mono fun u h _ => h
    · exact Eventually.of_forall fun _ hc => False.elim (hb hc)
  have ht' : Tendsto (fun t : ℕ => t^2/4) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 4] with t ht
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by dsimp; nlinarith)
  filter_upwards [ht'.eventually he,eventually_ge_atTop 4] with t ht ht₄
  obtain ⟨b,hb,hc,ha⟩ := amin_attained t m
  rw [ha]
  have hp : 1 ≤ t^2/4 := by have : 16 ≤ t^2 := by nlinarith
                            omega
  have hl : Real.log ((t^2/4:ℕ):ℝ) ≤ 2*Real.log t := by
    rw [← show Real.log ((t:ℝ)^2) = 2*Real.log t by simp [Real.log_pow]]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self (t^2) 4)
  have hq : (t:ℝ)^2 ≤ 8*((t^2/4:ℕ):ℝ) := by
    exact_mod_cast (show t^2 ≤ 8*(t^2/4) by omega)
  have hg : ((t^2/4:ℕ):ℝ) ≤ 2*(m.totient:ℝ)*#(ap t m b)*Real.log ((t^2/4:ℕ):ℝ) :=
    ht b hb hc
  nlinarith only [hq,hg,mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (m.totient:ℝ)*#(ap t m b) by positivity)]


lemma assemble {C A m t Z X L S : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (hC : m^2*m.totient^48 ≤ C*m^48)
    (hA : (t:ℝ)^2 ≤ 32*m.totient*A*Real.log t)
    (hZ : t^2 ≤ 8*m*Z) (hX : L ≤ 128*t^3*X) (hS : C*(A*Z*X) ≤ S) :
    (L:ℝ)*t*(m.totient:ℝ)^47 ≤ 32768*(m:ℝ)^47*S*Real.log t := by
  have hf := Nat.totient_pos.mpr hm
  have hlog := Real.log_nonneg (show 1 ≤ (t:ℝ) by exact_mod_cast ht)
  have hc : (m:ℝ)^2*(m.totient:ℝ)^48 ≤ C*(m:ℝ)^48 := by exact_mod_cast hC
  have hz : (t:ℝ)^2 ≤ 8*m*Z := by exact_mod_cast hZ
  have hx : (L:ℝ) ≤ 128*(t:ℝ)^3*X := by exact_mod_cast hX
  have hs : (C:ℝ)*(A*(Z:ℝ)*X) ≤ S := by exact_mod_cast hS
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)^2*m.totient*(t:ℝ)^3 by positivity)
  calc
    _ = ((m:ℝ)^2*(m.totient:ℝ)^48)*t^2*t^2*L := by ring
    _ ≤ (C*(m:ℝ)^48)*(32*m.totient*A*Real.log t)*(8*m*Z)*(128*(t:ℝ)^3*X) := by
      gcongr
    _ = 32768*(m:ℝ)^47*(C*(A*(Z:ℝ)*X))*Real.log t*(m^2*m.totient*(t:ℝ)^3) := by ring
    _ ≤ _ := by gcongr

lemma twice_floor {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2*b*(a/b) := by
  have he := Nat.mod_add_div a b
  have ht := Nat.mod_lt a hb
  have hu := Nat.le_mul_of_pos_right b ((Nat.le_div_iff_mul_le hb).mpr
    (show 1*b ≤ a by omega))
  rw [mul_assoc]
  omega

theorem local_mean {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, ∀ n L : ℕ, 2*t^4 ≤ n → n+L*w < (2*t)^4 → 64*t^3 ≤ L →
      (L:ℝ)*t*((2*w).totient:ℝ)^47 ≤
        32768*((2*w:ℕ):ℝ)^47*(∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ))*Real.log t := by
  have hm : 0 < 2*w := by omega
  have : NeZero (2*w) := ⟨hm.ne'⟩
  filter_upwards [amin_growth (2*w),eventually_ge_atTop (4*(2*w))] with t ht ht'
  intro n L hl hu hL
  have ht₁ : 1 ≤ t := by omega
  have hz : 4*(2*w) ≤ t^2 := ht'.trans (Nat.le_self_pow (by decide) _)
  have hs := pool_bound (A := amin t (2*w)) (Z := t^2/(4*(2*w))) (X := L/(64*t^3))
    hl hu (fun _ hb hc => amin_le _ hb hc)
    (by rw [← mul_assoc]; exact Nat.mul_div_le ..)
    (by rw [show 32*t^3*(2*w*(L/(64*t^3))) = (64*t^3*(L/(64*t^3)))*w by ring]
        exact Nat.mul_le_mul_right w (Nat.mul_div_le ..))
  rw [pool_sum hw] at hs
  rw [← Nat.cast_sum]
  exact assemble hm ht₁ (uniform_density _ n hm) ht
    (by simpa only [← mul_assoc,show (2:ℕ)*4=8 by decide] using twice_floor (by omega) hz)
    (by simpa only [← mul_assoc,show (2:ℕ)*64=128 by decide] using twice_floor (by positivity) hL)
    hs

end Averages
namespace Variance
open Products Frequencies Averages
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]

noncomputable def kernel (w L : ℕ) (k : ZMod N) :=
  ∑ j ∈ Icc 1 L, (phase k (j*w) - 1)

noncomputable def coeff (t w L : ℕ) (k : ZMod N) :=
  quartic t k * binary t k * conj (kernel w L k)

lemma inversion {t n : ℕ} (hN : 18*t^4 < N) (hn : n < N) :
    ∑ k : ZMod N, quartic t k * binary t k * conj (phase k n) = N * (count t n:ℂ) := by
  simp only [full_wave,wave,sum_mul]
  rw [sum_comm, count, ← sum_boole,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [ortho ((box_value (prime_box hu)).2.trans_lt hN) hn]
  split <;> simp

lemma one_shift {n w L t : ℕ} (hN : 18*t^4 < N) (hn : n+L*w < N) :
    ∑ k : ZMod N, coeff t w L k * conj (phase k n) =
      (N:ℂ)*((∑ j ∈ Icc 1 L, (count t (n+j*w):ℂ)) - L*count t n) := by
  have he (k : ZMod N) : coeff t w L k * conj (phase k n) =
      ∑ j ∈ Icc 1 L, (quartic t k * binary t k * conj (phase k (n+j*w)) -
        quartic t k * binary t k * conj (phase k n)) := by
    simp only [coeff,kernel,map_sum,map_sub,map_one,mul_sum,sum_mul,phase_add,map_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [sum_comm,mul_sub,mul_sum]
  have hc (j : ℕ) (hj : j ∈ Icc 1 L) : n+j*w < N :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_Icc.mp hj).2) _) hn
  simp only [sum_sub_distrib,inversion hN (by omega : n < N)]
  congr 1
  · exact sum_congr rfl fun j hj => inversion hN (hc j hj)
  · simp [nsmul_eq_mul];ring


lemma lower {C : ℝ} {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n+L*w < N)
    (hbad : ∀ n ∈ S, (a n:ℝ) ≤ C) {B : ℝ}
    (hh : ∀ n ∈ S, (L:ℝ)*C+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (#S:ℝ)*(N*B) ≤ (∑ k : ZMod N, coeff t w L k * conj (wave S id k)).re := by
  simp only [wave,map_sum,mul_sum,id_eq]
  rw [sum_comm,Complex.re_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n hn => ?_
  rw [one_shift hN (hs n hn)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.sub_re,Complex.re_sum]
  have hc : (count t n:ℝ) ≤ C := (Nat.cast_le.mpr (count_le t n)).trans (hbad n hn)
  gcongr
  nlinarith [hh n hn]

theorem variance {C : ℝ} {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n+L*w < N) (hbad : ∀ n ∈ S, (a n:ℝ) ≤ C) {B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ n ∈ S, (L:ℝ)*C+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2 := by
  have h := lower hN hs hbad hh
  have h' := h.trans ((Complex.re_le_norm _).trans (norm_sum_le _ _))
  simp only [norm_mul,Complex.norm_conj] at h'
  have h'' := (pow_le_pow_left₀ (by positivity) h' 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [target_energy (N := N) (S := S) (fun n hn => lt_of_le_of_lt (by omega) (hs n hn))] at h''
  rcases eq_empty_or_nonempty S with rfl | hne
  · simp; positivity
  have := card_pos.mpr hne
  have := NeZero.pos N
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)*#S by positivity)
  convert! h'' using 1
  ring

lemma kernel_norm (w L : ℕ) (k : ZMod N) : ‖kernel w L k‖ ≤ 2*L := by
  calc
    _ ≤ ∑ _j ∈ Icc 1 L, (2:ℝ) := by
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun j _ => (norm_sub_le ..).trans (by simp [phase_norm]; norm_num)
    _ = _ := by simp;ring


theorem outside {t H : ℕ} (hN : 18*t^4 < N) (ht : 64*H^4 ≤ t) (hH : 0 < H) (w L : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
    ∑ k ∈ (arcs N t H)ᶜ, ‖coeff t w L k‖^2 ≤
      (2*L*δ)^2 * (N*((t:ℝ)^4 * (17+16*Real.log (2*t^2)))) := by
  obtain ⟨δ,hd,hd',hsmall⟩ := arcs_max hH ht N
  refine ⟨δ,hd,hd',?_⟩
  calc
    _ ≤ ∑ k ∈ (arcs N t H)ᶜ, (2*L*δ)^2*‖binary t k‖^2 := by
      apply sum_le_sum
      intro k hk
      rw [coeff,norm_mul,norm_mul,Complex.norm_conj,← mul_pow, mul_comm _ ‖kernel ..‖,
        ← mul_assoc]
      gcongr
      · exact kernel_norm ..
      · exact hsmall k hk
    _ ≤ ∑ k : ZMod N, (2*L*δ)^2*‖binary t k‖^2 :=
      sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum,binary_energy hN]
      gcongr
      exact energy_log t

theorem all_variance {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ C : ℝ, ∀ {N : ℕ} [NeZero N], 18*t^4 < N →
      ∀ {L : ℕ}, 64*t^3 ≤ L → L*w < t^4 → ∀ {S : Finset ℕ},
        (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ (a n:ℝ) ≤ C) →
        ∀ {B : ℝ}, 0 ≤ B →
        32768*((2*w:ℕ):ℝ)^47*((L:ℝ)*C+B)*Real.log t ≤ (L:ℝ)*t*((2*w).totient:ℝ)^47 →
        (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2 := by
  filter_upwards [local_mean hw,Filter.eventually_gt_atTop 1] with t ht ht'
  intro C N _ hN L hL hL' S hs B hb hl
  apply variance hN (fun n hn => by have := (hs n hn).2.1;omega)
    (fun n hn => (hs n hn).2.2) hb
  intro n hn
  have h := (hs n hn).2.1
  have hu : n+L*w < (2*t)^4 := by nlinarith
  have h' := hl.trans (ht n L (hs n hn).1 hu hL)
  have hlog := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht')
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right h' hlog) (by positivity)

end Variance
namespace Residues
open Products Frequencies Averages Variance
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]

def pairs (q : ℕ) := (range q ×ˢ range q).filter fun u =>
  u.1^2 + u.2 ≡ u.2^2 + u.1 [MOD q]

def grid (d : ℕ × ℕ) := (range (2*d.2) ×ˢ range (3*d.1)).image fun u =>
  (d.1*u.1,d.2*u.2)

lemma grid_bound (q : ℕ) : #(q.divisorsAntidiagonal.biUnion grid) ≤ 6*q*#q.divisors := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _d ∈ q.divisorsAntidiagonal, 6*q := by
      apply sum_le_sum
      rintro ⟨a,b⟩ hd
      have he : a*b = q := (Nat.mem_divisorsAntidiagonal.mp hd).1
      apply card_image_le.trans
      simp only [card_product,card_range]
      rw [← he]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      apply Nat.mul_le_mul_left
      apply card_le_card_of_injOn Prod.fst
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨⟨d.2,(Nat.mem_divisorsAntidiagonal.mp hd).1.symm⟩,
          (Nat.mem_divisorsAntidiagonal.mp hd).2⟩
      · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
        change x = u at he
        subst u
        have h₁ : x*y = q := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have h₂ : x*v = q := (Nat.mem_divisorsAntidiagonal.mp hu).1
        have h₃ := (Nat.mem_divisorsAntidiagonal.mp hx).2
        have h₄ : 0 < x := Nat.pos_of_dvd_of_pos ⟨y,h₁.symm⟩ (by omega)
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left h₄ (h₁.trans h₂.symm))

lemma pair_bound (q : ℕ) (hq : 0 < q) : #(pairs q) ≤ 6*q*#q.divisors := by
  refine le_trans ?_ (grid_bound q)
  refine card_le_card_of_injOn (fun w => (w.1+q-w.2,w.1+w.2+q-1)) ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_coe,pairs,mem_filter,mem_product,mem_range] at h
    obtain ⟨⟨hx,hy⟩,he⟩ := h
    have hd : q ∣ (x+q-y)*(x+y+q-1) := by
      apply Nat.modEq_zero_iff_dvd.mp
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      replace he := (ZMod.natCast_eq_natCast_iff ..).mpr he
      push_cast at he
      rw [Nat.cast_mul,Nat.cast_sub (by omega : y ≤ x+q),
        Nat.cast_sub (by omega : 1 ≤ x+y+q)]
      push_cast
      rw [ZMod.natCast_self]
      linear_combination he
    obtain ⟨a,b,⟨i,hi⟩,⟨j,hj⟩,hab⟩ := Nat.dvd_mul.mp hd
    refine mem_biUnion.mpr ⟨(a,b),Nat.mem_divisorsAntidiagonal.mpr ⟨hab,hq.ne'⟩,
      mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,
        Prod.ext hi.symm hj.symm⟩⟩
    · change i < 2*b
      apply Nat.lt_of_mul_lt_mul_left (a := a)
      nlinarith only [hi,hab,show x+q-y < 2*q by omega]
    · change j < 3*a
      apply Nat.lt_of_mul_lt_mul_left (a := b)
      nlinarith only [hj,hab,show x+y+q-1 < 3*q by omega]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    simp only [mem_coe,pairs,mem_filter,mem_product,mem_range, Prod.mk.injEq] at hx hu he ⊢
    omega

lemma totient_lower (q : ℕ) (hq : 0 < q) : q ≤ #q.divisors*q.totient := by
  calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp



def pg (t q a : ℕ) := (t^2).primesLE.filter fun p => p%q = a

lemma pg_bound {t q : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) (a : ℕ) :
    (q:ℝ)*#(pg t q a)*Real.log t ≤ 170*(t:ℝ)^2*#q.divisors := by
  have hlt : q < t^2 := by nlinarith
  have hc : pg t q a ⊆ (range (t^2+1)).filter (fun p => p.Prime ∧ p%q = a%q) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp',by rw [← he,Nat.mod_mod]⟩
  have hp := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hc)).trans
    (HilbertDB.BrunTitchmarsh.brun_titchmarsh_AP _ _ _ hq hlt)
  push_cast at hp
  have hft := Nat.totient_pos.mpr hq
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have hlog := Real.log_pos ht'
  have hr : Real.log t ≤ Real.log ((t:ℝ)^2/q) := by
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ (by positivity),sq]
    gcongr
  have hp' := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hft) (hlog.trans_le hr))).mp hp
  have hlow : (q:ℝ) ≤ #q.divisors*(q.totient:ℝ) := by exact_mod_cast totient_lower q hq
  calc
    _ ≤ (#q.divisors*(q.totient:ℝ))*#(pg t q a)*Real.log ((t:ℝ)^2/q) := by gcongr
    _ = (#(pg t q a):ℝ)*(q.totient*Real.log ((t:ℝ)^2/q))*#q.divisors := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp' (by positivity)

def pcoll (t q : ℕ) := ((t^2).primesLE ×ˢ (t^2).primesLE).filter fun p =>
  (p.1^2).totient ≡ (p.2^2).totient [MOD q]

lemma coll_residue {q t p r : ℕ} (hq : 0 < q) (h : (p,r) ∈ pcoll t q) :
    (p%q,r%q) ∈ pairs q := by
  obtain ⟨h,hφ⟩ := mem_filter.mp h
  obtain ⟨hp,hr⟩ := mem_product.mp h
  have he (y : ℕ) (hy : y ∈ (t^2).primesLE) : (y^2).totient + y = y^2 := by
    have hy' := (Nat.mem_primesLE.mp hy).2
    rw [square_weight _ hy'.pos,Nat.totient_prime hy',← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hy'.pos,sq]
  have hh : p^2+r ≡ r^2+p [MOD q] := by
    rw [← he p hp,← he r hr,add_assoc,add_assoc,add_comm r p]
    exact hφ.add_right _
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
    mem_range.mpr (Nat.mod_lt _ hq)⟩,?_⟩
  have h1 := Nat.mod_modEq p q
  have h2 := Nat.mod_modEq r q
  exact ((h1.pow 2).add h2).trans (hh.trans ((h2.pow 2).add h1).symm)


lemma pcoll_bound {q t : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) :
    (q:ℝ)*#(pcoll t q)*(Real.log t)^2 ≤ 173400*(t:ℝ)^4*(#q.divisors:ℝ)^3 := by
  have hs : pcoll t q ⊆ (pairs q).biUnion fun u => pg t q u.1 ×ˢ pg t q u.2 := by
    rintro ⟨p,r⟩ h
    obtain ⟨hp,hr⟩ := mem_product.mp (mem_filter.mp h).1
    exact mem_biUnion.mpr ⟨_,coll_residue hq h,mem_product.mpr
      ⟨mem_filter.mpr ⟨hp,rfl⟩,mem_filter.mpr ⟨hr,rfl⟩⟩⟩
  have h := (card_le_card hs).trans card_biUnion_le
  simp only [card_product] at h
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hc
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
  calc
    _ = (#(pcoll t q):ℝ)*(q*Real.log t)^2 := by ring
    _ ≤ (∑ i ∈ pairs q, (#(pg t q i.1):ℝ)*#(pg t q i.2))*(q*Real.log t)^2 := by gcongr
    _ ≤ ∑ _ ∈ pairs q, (170*(t:ℝ)^2*#q.divisors)^2 := by
      rw [sum_mul]
      refine sum_le_sum fun u _ => ?_
      rw [show (#(pg t q u.1):ℝ)*#(pg t q u.2)*(q*Real.log t)^2 =
         (q*#(pg t q u.1)*Real.log t)*(q*#(pg t q u.2)*Real.log t) by ring,
        sq (170*(t:ℝ)^2*#q.divisors)]
      have := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
      exact mul_le_mul (pg_bound ht hq hqt _) (pg_bound ht hq hqt _) (by positivity) (by positivity)
    _ = (#(pairs q):ℝ)*(170*(t:ℝ)^2*#q.divisors)^2 := by simp
    _ ≤ (6*(q:ℝ)*#q.divisors)*(170*(t:ℝ)^2*#q.divisors)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast pair_bound q hq
    _ = _ := by ring


variable {q : ℕ} [NeZero q]

def centre (N : ℕ) (a : ZMod q) : ZMod N := ↑(a.val*(N/q))

lemma centre_phase (hd : q ∣ N) (a : ZMod q) (j : ℕ) :
    phase (centre N a) j = phase a j := by
  have hn : (q:ℂ)*((N/q:ℕ):ℂ) = N := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [phase,centre,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,
    phase,← ZMod.natCast_zmod_val a,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
  congr 1
  push_cast
  rw [div_eq_div_iff (by exact_mod_cast NeZero.ne N) (by exact_mod_cast NeZero.ne q)]
  simp only [ZMod.natCast_zmod_val]
  linear_combination 2*Real.pi*Complex.I*j*a.val*hn

lemma phase_freq (k l : ZMod N) (j : ℕ) :
    phase (k+l) j = phase k j * phase l j := by
  simp [phase,mul_add,AddChar.map_add_eq_mul]

lemma phase_reduced (k : ZMod N) (x : ℕ) : phase k (x%N) = phase k x := by
  simp only [phase,ZMod.natCast_mod]

lemma ortho_mod (x y : ℕ) :
    ∑ k : ZMod q, phase k x * conj (phase k y) = if x ≡ y [MOD q] then (q:ℂ) else 0 := by
  have h := (ortho
    (Nat.mod_lt x (NeZero.pos q)) (Nat.mod_lt y (NeZero.pos q)))
  simp only [phase_reduced] at h
  rw [h]
  split <;> split <;> first | rfl | contradiction

noncomputable def primeSum (t : ℕ) (k : ZMod N) := wave (t^2).primesLE (fun p => (p^2).totient) k
noncomputable def triSum (t : ℕ) (k : ZMod N) := wave (Icc 1 (t^2)) tri k

lemma binary_split (t : ℕ) (k : ZMod N) : binary t k = primeSum t k * triSum t k := by
  simp only [binary,primeSum,triSum,wave,Products.P,sum_product,sum_mul_sum,Q,phase_add]

lemma prime_pair (hd : q ∣ N) (b : ZMod N) (x y : ℕ) :
    ‖∑ a : ZMod q, phase (centre N a + b) x * conj (phase (centre N a + b) y)‖ =
    if x ≡ y [MOD q] then (q:ℝ) else 0 := by
  have hh (a : ZMod q) : phase (centre N a + b) x * conj (phase (centre N a + b) y) =
      phase a x * conj (phase a y) * (phase b x * conj (phase b y)) := by
    simp only [phase_freq,centre_phase hd,map_mul]
    ring
  simp_rw [hh]
  rw [← sum_mul,ortho_mod,norm_mul,norm_mul,Complex.norm_conj,phase_norm,phase_norm]
  split <;> simp


lemma prime_average (hd : q ∣ N) (b : ZMod N) (t : ℕ) :
    ∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2 ≤ (q:ℝ)*#(pcoll t q) := by
  let T := (t^2).primesLE
  have he (k : ZMod N) :
      ((‖primeSum t k‖^2:ℝ):ℂ) =
      ∑ u ∈ T ×ˢ T, phase k (u.1^2).totient * conj (phase k (u.2^2).totient) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',primeSum,wave,map_sum,sum_mul_sum,sum_product]
  have h := (Complex.norm_real (∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2))
  rw [Real.norm_of_nonneg (by positivity)] at h
  rw [← h,Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  simp_rw [prime_pair hd]
  rw [pcoll,← sum_boole,mul_sum]
  apply sum_le_sum
  intro u _
  split <;> simp

theorem primes_on_arcs (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    (∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2)*(Real.log t)^2 ≤
      173400*(t:ℝ)^4*(#q.divisors:ℝ)^3 :=
  (mul_le_mul_of_nonneg_right (prime_average hd b t) (sq_nonneg _)).trans
    (pcoll_bound ht (NeZero.pos _) hqt)

end Residues
namespace Periods
open Products Frequencies Averages Variance Residues
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

lemma translate (f : ℕ → ℂ) (d n : ℕ) :
    (∑ j ∈ range n, f (d+j)) + ∑ j ∈ range d, f j =
    (∑ j ∈ range d, f (n+j)) + ∑ j ∈ range n, f j := by
  rw [add_comm,← sum_range_add,add_comm _ (∑ j ∈ range n, f j),← sum_range_add,add_comm d n]

lemma period_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range n, f (d+j) = ∑ j ∈ range n, f j := by
  have h := translate f d n
  simp_rw [hf] at h
  exact add_right_cancel (h.trans (add_comm ..))

lemma repeat_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range (d*n), f j = (d:ℂ)*∑ j ∈ range n, f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,sum_range_add,period_sum hf,ih,Nat.cast_succ,add_mul,one_mul]

noncomputable def average (n : ℕ) (f : ℕ → ℂ) := (∑ i ∈ range n, f i)/(n:ℂ)

noncomputable def G4 (a : ZMod q) := average q fun j => phase a (j^4)
noncomputable def G2 (a : ZMod q) := average (2*q) fun j => phase a (tri j)

lemma is_periodic (a : ZMod q) {x y : ℕ} (h : x ≡ y [MOD q]) :
    phase a x = phase a y := by rw [phase,phase,(ZMod.natCast_eq_natCast_iff ..).mpr h]

lemma four_period (a : ZMod q) (j : ℕ) : phase a ((q+j)^4) = phase a (j^4) :=
  is_periodic a (Nat.ModEq.pow 4 (by simp [Nat.ModEq]))

lemma tri_add (i j : ℕ) : tri (i+j) = tri i+tri j+i*j := by
  nlinarith only [tri_twice i,tri_twice j,tri_twice (i+j)]

lemma tri_period (a : ZMod q) (j : ℕ) : phase a (tri (2*q+j)) = phase a (tri j) := by
  apply is_periodic
  rw [tri_add,show tri (2*q) = q*(2*q+1) by nlinarith only [tri_twice (2*q)],
    mul_assoc, mul_comm 2 (q*j)]
  simp [Nat.ModEq,mul_assoc]


lemma phase_one {a : ZMod q} (ha : IsUnit a) (h : ℕ) :
    phase a h = 1 ↔ q ∣ h := by
  rw [phase, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff]
  rw [← ZMod.natCast_eq_zero_iff]
  exact ⟨fun he => ha.mul_right_cancel (by rw [zero_mul,he]),fun he => by rw [he,zero_mul]⟩

lemma triangular_corr (a : ZMod q) (h : ℕ) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) =
    phase a (tri h) * ∑ z ∈ range (2*q), phase a h ^ z := by
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [tri_add,phase_add,phase_add,phase_mul,
    show ∀ w u v : ℂ, w*u*v*conj u = w*v*(u*conj u) from fun _ _ _ => by ring,
    Complex.mul_conj',phase_norm]
  simp

lemma triangular_zero {a : ZMod q} (ha : IsUnit a) (h : ℕ) (hh : ¬q ∣ h) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) = 0 := by
  rw [triangular_corr]
  apply mul_eq_zero_of_right
  apply (mul_eq_zero.mp (show (∑ z ∈ range (2*q), phase a h ^ z) * (phase a h-1) = 0 by
    rw [geom_sum_mul,← phase_mul,(phase_one ha _).mpr (dvd_mul_of_dvd_right (dvd_mul_left ..) _),
      sub_self])).resolve_right (sub_ne_zero.mpr (mt (phase_one ha h).mp hh))

lemma triangular_energy (a : ZMod q) :
    ((‖∑ j ∈ range (2*q), phase a (tri j)‖^2:ℝ):ℂ) =
    ∑ h ∈ range (2*q), ∑ z ∈ range (2*q), phase a (tri (h+z))*conj (phase a (tri z)) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,mul_sum,sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_mul,← period_sum (f := fun z => phase a (tri z)) (tri_period a) z]
  simp_rw [add_comm z]

lemma triangular_bound {a : ZMod q} (ha : IsUnit a) :
    q*‖G2 a‖^2 ≤ 1 := by
  let f (h : ℕ) := ∑ z ∈ range (2*q), phase a (tri (h+z))*conj (phase a (tri z))
  have hc : ({h ∈ range (2*q) | q ∣ h} : Finset ℕ) ⊆ {0,q} := by
    intro h hh
    obtain ⟨hh,⟨j,rfl⟩⟩ := mem_filter.mp hh
    have : j < 2 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm q 2];exact mem_range.mp hh)
    interval_cases j <;> simp
  have hn : ‖∑ h ∈ range (2*q), f h‖ ≤ 4*(q:ℝ) := by
    rw [← sum_subset (filter_subset (fun h => q ∣ h) _) (by
      intro i hi hi'
      exact triangular_zero ha i fun h => hi' (mem_filter.mpr ⟨hi,h⟩))]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _h ∈ {h ∈ range (2*q) | q ∣ h}, (2:ℝ)*q := by
        refine sum_le_sum fun h _ => (norm_sum_le _ _).trans ?_
        simp [phase_norm]
      _ ≤ ∑ _h ∈ ({0,q} : Finset ℕ), (2:ℝ)*q :=
        sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => by positivity)
      _ = _ := by rw [sum_pair (NeZero.ne q).symm];ring
  change ‖∑ h ∈ range (2*q), ∑ z ∈ range (2*q), _‖ ≤ _ at hn
  rw [← triangular_energy a, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hn
  rw [G2,average,norm_div,Complex.norm_natCast,div_pow,← mul_div_assoc,
    div_le_iff₀ (by have := NeZero.pos q; positivity)]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg q : (0:ℝ) ≤ q)]


lemma avg_bound {n : ℕ} {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖average n f‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [average]
  rw [average,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := range n) (fun i _ => hf i)

lemma quartic_period (a : ZMod q) {t : ℕ} (hd : q ∣ t) :
    quartic t a = (t:ℂ)*G4 a := by
  have hp (j : ℕ) : phase a ((t+j)^4) = phase a (j^4) := by
    apply is_periodic
    apply Nat.ModEq.pow
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right j
  rw [quartic,wave,xs,sum_Ico_eq_sum_range,show 2*t-t=t by omega]
  simp_rw [hp]
  obtain ⟨r,rfl⟩ := hd
  rw [mul_comm q r,repeat_sum (f := fun j => phase a (j^4)) (four_period a),G4,average]
  push_cast
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

lemma large_multiple {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H) (hhq : 24*H^7 < q) :
    ∃ t, 64*H^4 ≤ t ∧ q ∣ t ∧ ¬ Near a t H := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image (Icc 1 (24*H^7)) (fun i => ‖phase a i-1‖)
    (nonempty_Icc.mpr (by have := Nat.one_le_pow 7 H hh;omega))
  have hi' : 0 < ‖phase a i-1‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro h
    have := Nat.le_of_dvd (mem_Icc.mp hi).1 ((phase_one ha i).mp h)
    have := (mem_Icc.mp hi).2
    omega
  obtain ⟨r,hr⟩ := exists_nat_gt (216*(H:ℝ)^15/‖phase a i-1‖)
  let t := q*(r+64*H^4)
  have ht : r+64*H^4 ≤ t := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  refine ⟨t,by omega,dvd_mul_right ..,?_⟩
  rintro ⟨m,hm,he⟩
  have h' : (r:ℝ) ≤ (t:ℝ)^4 := by
    exact_mod_cast (le_trans (show r ≤ t by omega) (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  exact (not_lt_of_ge (le_trans (mul_le_mul h' (hmin m hm) (norm_nonneg _) (by positivity)) he))
    ((div_lt_iff₀ hi').mp hr)

lemma small_denominator {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H)
    (hhq : 24*H^7 < q) : (H:ℝ)*‖G4 a‖^8 ≤ 1024 := by
  obtain ⟨t,ht,hd,hn⟩ := large_multiple ha hh hhq
  have h := weyl_bound a hh ht hn
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [quartic_period a hd,norm_mul,Complex.norm_natCast,mul_pow,mul_comm ((t:ℝ)^8),
    ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by positivity)

def scale : ℕ := 24*2^7*1024^7

theorem complete_fourth {a : ZMod q} (ha : IsUnit a) :
    (q:ℝ)*‖G4 a‖^56 ≤ scale := by
  have hq := NeZero.pos q
  obtain ⟨H,_,h₁,h₂⟩ := floor_aux (fun i => 24*i^7) (by decide)
    (fun i => Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_succ_self i)
      (by decide)) (by decide)) (q-1) q (by
        have := Nat.le_self_pow (by decide : 7 ≠ 0) q;omega)
  by_cases hh : H = 0
  · have hl : q ≤ 24 := by subst H;norm_num at h₂;omega
    have hq' : (q:ℝ) ≤ 24 := by exact_mod_cast hl
    have h : ‖G4 a‖ ≤ 1 := avg_bound fun _ => (phase_norm ..).le
    have h' : ‖G4 a‖^56 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    exact (mul_le_mul hq' h' (by positivity) (by norm_num)).trans (by norm_num [scale])
  have hh' : 0 < H := by omega
  have hs := small_denominator ha hh' (by omega)
  have hq' : (q:ℝ) ≤ 24*(2*(H:ℝ))^7 := by
    exact_mod_cast (show q ≤ 24*(2*H)^7 from (show q ≤ 24*(H+1)^7 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  calc
    _ ≤ 24*(2*(H:ℝ))^7*‖G4 a‖^56 := by gcongr
    _ = 24*2^7*((H:ℝ)*‖G4 a‖^8)^7 := by ring
    _ ≤ 24*2^7*(1024:ℝ)^7 := by gcongr
    _ = _ := by norm_num [scale]

end Periods
namespace Blocks
open Products Frequencies Averages Variance Residues Periods
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

lemma norm_sum_unit {α : Type} {f : α → ℂ} (s : Finset α) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ #s :=
  (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := s) (fun i _ => h i))

lemma shift (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) (d n : ℕ) :
    ‖(∑ j ∈ range n, f j) - ∑ j ∈ range n, f (d+j)‖ ≤ 2*d := by
  have he : (∑ j ∈ range n, f j) - ∑ j ∈ range n, f (d+j) =
      (∑ j ∈ range d, f j) - ∑ j ∈ range d, f (n+j) := by
    have hh := translate f d n
    linear_combination -1 * hh
  rw [he]
  apply (norm_sub_le ..).trans
  have h := norm_sum_unit (range d) hf
  have h' := norm_sum_unit (f := fun j => f (n+j)) (range d) (fun j => hf _)
  rw [card_range] at h h'
  linarith

lemma shift_slow (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    (d n : ℕ) {E : ℝ} (hn : 0 < n)
    (he : ∀ j < n, (n:ℝ)*‖g (d+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - ∑ j ∈ range n, f (d+j)*g j‖ ≤ 2*d+E := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range n, f (d+j)*g (d+j)) _).trans ?_
  apply add_le_add (shift (fun i => f i*g i) (by simp [hf,hg]) d n)
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ range n, E/n := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,norm_mul,hf,one_mul,le_div_iff₀ (by positivity),mul_comm]
      exact he i (mem_range.mp hi)
    _ = E := by simp;field_simp

lemma blocks (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hp : ∀ i, f (d+i) = f i)
    {E : ℝ} (he : ∀ h < d, ∀ j < n, (n:ℝ)*‖g (h+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - average d f * ∑ j ∈ range n, g j‖ ≤ 2*d+E := by
  let F := ∑ j ∈ range n, f j*g j
  have ha : (d:ℂ)*(F - average d f * ∑ j ∈ range n, g j) =
      ∑ h ∈ range d, (F - ∑ j ∈ range n, f (h+j)*g j) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm,mul_sub,← mul_assoc,
      average,mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0),mul_sum]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ·
      rw [← sum_mul,← period_sum hp j]; simp_rw [add_comm j]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  rw [← Complex.norm_natCast,← norm_mul,ha,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← nsmul_eq_mul,← card_range d,← sum_const,card_range]
  exact sum_le_sum fun h hh => (shift_slow f g hf hg h n hn (he h (mem_range.mp hh))).trans
    (by have := mem_range.mp hh;gcongr)


lemma phase_step (k : ZMod N) {x y : ℕ} (h : x ≤ y) :
    ‖phase k y-phase k x‖ ≤ ((y-x:ℕ):ℝ)*‖phase k 1-1‖ := by
  have he : phase k y-phase k x = (phase k 1^(y-x)-1)*phase k x := by
    rw [← phase_mul,one_mul,sub_mul,one_mul,← phase_add,Nat.sub_add_cancel h]
  rw [he,norm_mul,phase_norm,mul_one]
  exact telescoping (phase_norm ..) _

lemma phase_error (k : ZMod N) {n t x y A : ℕ} {R : ℝ}
    (h : x ≤ y) (hxy : n*(y-x) ≤ A*t^4)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) :
    (n:ℝ)*‖phase k y-phase k x‖ ≤ A*R := by
  calc
    _ ≤ (n:ℝ)*(((y-x:ℕ):ℝ)*‖phase k 1-1‖) :=
      mul_le_mul_of_nonneg_left (phase_step k h) (by positivity)
    _ ≤ A*t^4*‖phase k 1-1‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc];gcongr

lemma wave_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) (p : ℕ → ℕ)
    {T n : ℕ} (hT : 0 < T) (hn : 0 < n) (l : ℕ)
    (hp : ∀ i, phase a (p (T+i)) = phase a (p i)) {E : ℝ}
    (he : ∀ h < T, ∀ j < n, (n:ℝ)*‖phase b (p (l+(h+j)))-phase b (p (l+j))‖ ≤ E) :
    ‖wave (Ico l (l+n)) p (centre N a+b) -
       average T (fun i => phase a (p i))*wave (Ico l (l+n)) p b‖ ≤ 2*T+E := by
  have hh := blocks (fun i => phase a (p (l+i))) (fun i => phase b (p (l+i)))
    (fun _ => phase_norm ..) (fun _ => phase_norm ..) hT hn
    (fun i => by rw [add_left_comm,hp]) he
  simp only [wave,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,phase_freq,centre_phase hd]
  simpa only [average,period_sum (f := fun i => phase a (p i)) hp l] using hh

lemma quartic_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖quartic t (centre N a+b)-G4 a*quartic t b‖ ≤ 2*q+↑(256*q:ℕ)*R := by
  have ht := (NeZero.pos q).trans_le hqt
  rw [quartic,quartic,xs, two_mul]
  apply wave_blocks hd a b (·^4) (NeZero.pos _) ht t (four_period a)
  intro h hh i hi
  apply phase_error _ (Nat.pow_le_pow_left (by omega) _) _ hb
  have hv := fourth_steps (d := t+i) (u := t+(h+i)) (t := 2*t) (by omega) (by omega)
  rw [show t+(h+i)-(t+i) = h by omega] at hv
  have hh' := Nat.mul_le_mul_left (32*(2*t)^3) hh.le
  have hl : (t+(h+i))^4-(t+i)^4 ≤ 32*(2*t)^3*q := by omega
  exact (Nat.mul_le_mul_left t hl).trans (le_of_eq (by ring))


lemma triangular_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖triSum t (centre N a+b)-G2 a*triSum t b‖ ≤ 2*↑(2*q:ℕ)+↑(6*q:ℕ)*R := by
  have ht := (NeZero.pos q).trans_le hqt
  have hI : Icc 1 (t^2) = Ico 1 (1+t^2) := by ext; simp; omega
  rw [triSum,triSum,hI]
  apply wave_blocks hd a b tri (by have := NeZero.pos q;positivity) (by positivity) 1 (tri_period a)
  intro h hh i hi
  rw [← add_assoc,add_comm 1 h,add_assoc,tri_add]
  apply phase_error _ (by omega) _ hb
  have hu : tri h ≤ h*t^2*2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) t
    have hw := Nat.mul_le_mul_left h (by omega : h+1 ≤ 4*t^2)
    nlinarith only [hw,tri_twice h]
  have hv := Nat.mul_le_mul_left h (show 1+i ≤ t^2 by omega)
  have hl : tri h + tri (1+i) + h*(1+i) - tri (1+i) ≤ 3*h*t^2 := by rw [mul_assoc];omega
  apply (Nat.mul_le_mul_left (t^2) hl).trans
  nlinarith only [Nat.mul_le_mul_right (t^4) hh.le]

lemma wave_norm {α : Type} (A : Finset α) (f : α → ℕ) (k : ZMod N) :
    ‖wave A f k‖ ≤ #A := norm_sum_unit _ fun _ => (phase_norm ..).le

lemma quartic_norm (t : ℕ) (k : ZMod N) : ‖quartic t k‖ ≤ t := by
  simpa only [quartic,xs_card] using wave_norm (xs t) (·^4) k

lemma tri_norm (t : ℕ) (k : ZMod N) : ‖triSum t k‖ ≤ (t:ℝ)^2 := by
  apply (wave_norm ..).trans
  rw [← Nat.cast_pow,Nat.cast_le,Nat.card_Icc];omega

lemma prime_norm (t : ℕ) (k : ZMod N) : ‖primeSum t k‖ ≤ (t:ℝ)^2 := by
  apply (wave_norm ..).trans
  rw [← Nat.cast_pow,Nat.cast_le]
  apply le_trans (b := #(Icc 1 (t^2))) _ (by simp)
  apply card_le_card
  intro p hp
  obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
  exact mem_Icc.mpr ⟨hp'.pos,hp⟩

end Blocks
namespace Spread
open Products Frequencies Averages Variance Residues Periods Blocks
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

def delta (x : ℕ) := (x+1)^4-x^4
def slab (x : ℕ) := Ico (x^4) ((x+1)^4)

noncomputable def part (x : ℕ) (k : ZMod N) := wave (slab x) id k / (delta x:ℂ)
noncomputable def smooth (t : ℕ) (k : ZMod N) := ∑ x ∈ xs t, part x k

lemma delta_formula (x : ℕ) : delta x = 4*x^3+6*x^2+4*x+1 := by
  unfold delta
  exact Nat.sub_eq_of_eq_add (by ring)

lemma delta_pos (x : ℕ) : 0 < delta x := by rw [delta_formula];omega

lemma delta_lower (x : ℕ) : x^3 ≤ delta x := by rw [delta_formula];omega

lemma delta_mono : Monotone delta := by
  intro x y h
  rw [delta_formula,delta_formula]
  gcongr

lemma slab_size (x : ℕ) : #(slab x) = delta x := Nat.card_Ico ..

lemma part_norm (x : ℕ) (k : ZMod N) : ‖part x k‖ ≤ 1 := by
  have := delta_pos x
  rw [part,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul,← slab_size]
  exact wave_norm ..

lemma smooth_norm (t : ℕ) (k : ZMod N) : ‖smooth t k‖ ≤ t := by
  simpa only [smooth,xs_card] using norm_sum_unit (xs t) (fun i => part_norm i k)

lemma smooth_error {t : ℕ} (k : ZMod N) {R : ℝ} (ht : 0 < t)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) : ‖quartic t k - smooth t k‖ ≤ 32*R := by
  have he (x : ℕ) (hx : x ∈ xs t) :
      ‖phase k (x^4)-part x k‖ ≤ 32*R/(t:ℝ) := by
    have hdx := delta_pos x
    have heq : phase k (x^4)-part x k =
        (∑ j ∈ slab x, (phase k (x^4)-phase k j))/(delta x:ℂ) := by
      rw [part,wave,sum_sub_distrib,sum_const,slab_size,nsmul_eq_mul,sub_div,
        mul_div_cancel_left₀ _ (by exact_mod_cast hdx.ne' : (delta x:ℂ) ≠ 0)]
      rfl
    rw [heq,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ slab x, 32*R/(t:ℝ) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
        have hu := fourth_steps (show x ≤ x+1 by omega)
          (show x+1 ≤ 2*t from (mem_Ico.mp hx).2)
        rw [Nat.add_sub_cancel_left,mul_one] at hu
        have hu' : t*(j-x^4) ≤ 32*t^4 := (Nat.mul_le_mul_left t
          (show j-x^4 ≤ 32*t^3 by omega)).trans (le_of_eq (by ring))
        rw [norm_sub_rev,le_div_iff₀ (by positivity),mul_comm]
        simpa only [Nat.cast_ofNat] using phase_error k hj hu' hk
      _ = _ := by rw [sum_const,nsmul_eq_mul,slab_size,mul_comm]
  rw [quartic,wave,smooth,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,xs_card,mul_div_cancel₀ _ (by positivity)]


lemma disjoint_slabs {x y i : ℕ} (hx : i ∈ slab x) (hy : i ∈ slab y) : x = y := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hy
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((h₂.trans_le (Nat.pow_le_pow_left (show x+1 ≤ y from h) 4)).not_ge h₃)
  · exact h
  · exact False.elim ((h₄.trans_le (Nat.pow_le_pow_left (show y+1 ≤ x from h) 4)).not_ge h₁)

omit [NeZero N] in
lemma slab_N {t x : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t) :
    ∀ i ∈ slab x, i < N := by
  intro i hi
  have h := Nat.pow_le_pow_left (show x+1 ≤ 2*t from (mem_Ico.mp hx).2) 4
  have := (mem_Ico.mp hi).2
  nlinarith

lemma part_disjoint {t x y : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t)
    (hy : y ∈ xs t) (he : y ≠ x) :
    ∑ k : ZMod N, part x k * conj (part y k) = 0 := by
  simp only [part,map_div₀,div_mul_div_comm,← sum_div]
  rw [wave_inner _ _ id id (slab_N hN hx) (slab_N hN hy)]
  have hh : {p ∈ slab x ×ˢ slab y | id p.1 = id p.2} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨i,j⟩ h
    obtain ⟨h,hj⟩ := mem_filter.mp h
    change i = j at hj
    subst j
    exact he (disjoint_slabs (mem_product.mp h).2 (mem_product.mp h).1)
  rw [hh];simp

lemma smooth_inner {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖smooth t k‖^2 = ∑ x ∈ xs t, ∑ k : ZMod N, ‖part x k‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj',smooth,map_sum,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm,sum_eq_single_of_mem x hx]
  exact fun y hy he => part_disjoint hN hx hy he

lemma smooth_energy {t : ℕ} (hN : 18*t^4 < N) (ht : 0 < t) :
    (t:ℝ)^2*∑ k : ZMod N, ‖smooth t k‖^2 ≤ N := by
  rw [smooth_inner hN,mul_sum]
  calc
    _ ≤ ∑ _x ∈ xs t, (N:ℝ)/t := by
      apply sum_le_sum
      intro x hx
      simp only [part,norm_div,Complex.norm_natCast,div_pow,← sum_div]
      rw [target_energy (slab_N hN hx),slab_size]
      have hd : (t:ℝ)^3 ≤ delta x := by
        exact_mod_cast (Nat.pow_le_pow_left (mem_Ico.mp hx).1 3).trans (delta_lower x)
      have := delta_pos x
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    _ = _ := by rw [sum_const,nsmul_eq_mul,xs_card,mul_div_cancel₀ _ (by positivity)]


lemma endpoints (k : ZMod N) (x : ℕ) : part x k*(phase k 1-1) =
    (phase k ((x+1)^4)-phase k (x^4))/(delta x:ℂ) := by
  rw [part,div_mul_eq_mul_div,wave,sum_mul]
  simp only [id_eq,mul_sub,mul_one,← phase_add]
  rw [slab,sum_Ico_eq_sub,sum_range_sub,sum_range_sub]
  · ring
  exact Nat.pow_le_pow_left (Nat.le_succ _) _

lemma variation {t u : ℕ} (hu : t ≤ u) (k : ZMod N) :
    ‖(∑ x ∈ Ico t u, part x k*(phase k 1-1)) - phase k (u^4)/(delta u:ℂ)‖ ≤
      2/(delta t:ℝ) - 1/(delta u:ℝ) := by
  induction u,hu using Nat.le_induction with
  | base =>
    simp [phase_norm,div_eq_mul_inv]
    linarith
  | succ u hu ih =>
    let r := phase k ((u+1)^4)
    have he : ‖r/(delta u:ℂ) - r/(delta (u+1):ℂ)‖ =
        1/(delta u:ℝ) - 1/(delta (u+1):ℝ) := by
      have hi := delta_pos u
      have h := one_div_le_one_div_of_le (Nat.cast_pos.mpr hi : 0 < (delta u:ℝ))
        (Nat.cast_le.mpr (delta_mono (Nat.le_succ u)))
      rw [show r/(delta u:ℂ) - r/(delta (u+1):ℂ) =
          r*((1/(delta u:ℝ)-1/(delta (u+1):ℝ):ℝ):ℂ) by push_cast;ring,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h),phase_norm,one_mul]
    rw [sum_Ico_succ_top hu,endpoints]
    have hf := norm_add_le ((∑ x ∈ Ico t u, part x k*(phase k 1-1)) - phase k (u^4)/(delta u:ℂ))
      (r/(delta u:ℂ) - r/(delta (u+1):ℂ))
    rw [he] at hf
    apply le_trans _ (hf.trans (by linarith : _ ≤ 2/(delta t:ℝ) - 1/(delta (u+1):ℝ)))
    apply le_of_eq
    congr 1
    unfold r
    ring

lemma smooth_derivative (t : ℕ) (k : ZMod N) :
    (t:ℝ)^3*‖smooth t k*(phase k 1-1)‖ ≤ 2 := by
  have h := variation (show t ≤ 2*t by omega) k
  have h' := norm_sub_le_norm_sub_add_norm_sub
    ((∑ x ∈ Ico t (2*t), part x k*(phase k 1-1))) (phase k ((2*t)^4)/(delta (2*t):ℂ)) 0
  rw [sub_zero,sub_zero,norm_div,Complex.norm_natCast,phase_norm] at h'
  rw [smooth,xs,sum_mul]
  have ht := delta_pos t
  refine (mul_le_mul_of_nonneg_right (show (t:ℝ)^3 ≤ delta t by exact_mod_cast delta_lower t)
    (norm_nonneg _)).trans ?_
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  linarith


lemma shift_est {s : ℕ} (hs : s < N) (t : ℕ) :
    (t:ℝ)^6*∑ k : ZMod N, ‖smooth t k*(phase k s-1)‖^2 ≤ 4*N*s := by
  have he (k : ZMod N) : phase k s-1 = (phase k 1-1)*wave (range s) id k := by
    rw [wave]
    have he (i : ℕ) : phase k (id i) = phase k 1^i := by rw [← phase_mul,one_mul]; rfl
    simp_rw [he]
    rw [mul_comm,geom_sum_mul,← phase_mul,one_mul]
  have hi : ∀ j ∈ range s, j < N := fun _ h => (mem_range.mp h).trans hs
  rw [mul_sum]
  calc
    _ ≤ ∑ k : ZMod N, 4*‖wave (range s) id k‖^2 := by
      refine sum_le_sum fun k _ => ?_
      rw [he,← mul_assoc,norm_mul,mul_pow,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h := pow_le_pow_left₀ (by positivity) (smooth_derivative t k) 2
      rw [mul_pow,← pow_mul] at h
      norm_num at h
      simpa only [norm_mul] using h
    _ = _ := by rw [← mul_sum,target_energy hi,card_range,mul_assoc]

lemma small_kernel {t L w : ℕ} (hw : L*w < N) :
    (t:ℝ)^6 * ∑ b : ZMod N, ‖smooth t b*kernel w L b‖^2 ≤ 4*N*(L:ℝ)^2*(L*w:ℝ) := by
  have h (k : ZMod N) : ‖smooth t k * kernel w L k‖^2 ≤
      L * ∑ j ∈ Icc 1 L, ‖smooth t k*(phase k (j*w)-1)‖^2 := by
    rw [kernel,mul_sum]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℝ) (Icc 1 L) 1
      (fun j => ‖smooth t k*(phase k (j*w)-1)‖)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun k _ => h k)) (by positivity)).trans
  rw [← mul_sum,sum_comm,mul_left_comm]
  conv_lhs => rhs;rw [mul_sum]
  calc
    _ ≤ (L:ℝ)*∑ _j ∈ Icc 1 L, 4*N*((L*w:ℕ):ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      have hh := Nat.mul_le_mul_right w (mem_Icc.mp hi).2
      exact (shift_est (hh.trans_lt hw) t).trans (by gcongr)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc];simp;ring

lemma centre_kernel (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {w : ℕ}
    (hw : q ∣ w) (L : ℕ) : kernel w L (centre N a+b) = kernel w L b := by
  apply sum_congr rfl
  intro j _
  have he : phase a (j*w) = 1 := by
    rw [phase,(ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_of_dvd_right hw j),
      zero_mul,AddChar.map_zero_eq_one]
  rw [phase_freq,centre_phase hd,he,one_mul]

end Spread
namespace Major
open Products Frequencies Averages Variance Residues Periods Blocks Spread
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

lemma div_exists (j : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ q : ℕ, 0 < j → (#q.divisors:ℝ)^j ≤ c*q := by
  refine ⟨↑((j^j)^(2^j):ℕ), by positivity, fun q hj => ?_⟩
  exact_mod_cast divisor_power q j hj

noncomputable def rc (j : ℕ) : ℝ := (div_exists j).choose
noncomputable def root (q : ℕ) : ℝ := (q:ℝ)^((1:ℝ)/56)
noncomputable def den (q : ℕ) : ℝ := q*root q
noncomputable def C : ℝ := 1+rc 168*(scale:ℝ)^2

lemma rc_nonneg (j : ℕ) : 0 ≤ rc j := (div_exists j).choose_spec.1
lemma C_nonneg : 0 ≤ C := by unfold C; have := rc_nonneg 168; positivity

lemma root_pos (q : ℕ) (hq : 0 < q) : 0 < root q := by unfold root; positivity
lemma den_pos (q : ℕ) (hq : 0 < q) : 0 < den q := mul_pos (Nat.cast_pos.mpr hq) (root_pos q hq)

lemma root_pow (q : ℕ) : (root q)^56 = q := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma div_cast (q j : ℕ) (hj : 0 < j) : (#q.divisors:ℝ)^j ≤ rc j*q := by
  exact (div_exists j).choose_spec.2 q hj

lemma absorb {x D : ℝ} (hx : 0 ≤ x) (_hD : 0 ≤ D)
    (hd : D^168 ≤ rc 168*q) (hh : q*x^56 ≤ scale) :
    root q*D^3*x^2 ≤ C := by
  have hq := NeZero.pos q
  have hc := rc_nonneg 168
  have h₁ : (root q*D^3*x^2)^56 ≤ rc 168*(scale:ℝ)^2 := by
    rw [mul_pow,mul_pow,root_pow,← pow_mul,← pow_mul]
    calc
      _ ≤ (q:ℝ)*(rc 168*q)*x^(2*56) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
      _ = rc 168*(q*x^56)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hc
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  by_contra! h
  have h' := pow_le_pow_right₀ (hC.trans h.le) (by decide : (1:ℕ) ≤ 56)
  rw [pow_one] at h'
  unfold C at h
  linarith

lemma complete {a : ZMod q} (ha : IsUnit a) :
    den q * (#q.divisors:ℝ)^3 * (‖G4 a‖^2*‖G2 a‖^2) ≤ C := by
  have h := absorb (q := q) (norm_nonneg _) (by positivity)
    (div_cast q 168 (by decide)) (complete_fourth ha)
  rw [den]
  calc
    _ = (root q * (#q.divisors:ℝ)^3 * ‖G4 a‖^2)*(q*‖G2 a‖^2) := by ring
    _ ≤ C*1 := mul_le_mul h (triangular_bound ha) (by positivity) C_nonneg
    _ = _ := mul_one _


noncomputable def units (q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact univ.filter IsUnit

lemma units_mem {a : ZMod q} : a ∈ units q ↔ IsUnit a := by
  classical
  simp [units]

noncomputable def localTerm (t : ℕ) (a : ZMod q) (b : ZMod N) :=
  G4 a * G2 a * primeSum t (centre N a+b)

theorem local_bound (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖localTerm t a b‖^2 ≤
      173400*C*(t:ℝ)^4 := by
  have hq := NeZero.pos q
  have hδ : 0 < #q.divisors := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩⟩
  have hc := C_nonneg
  apply le_of_mul_le_mul_right _ (show 0 < (#q.divisors:ℝ)^3 by positivity)
  rw [mul_sum,sum_mul]
  calc
    _ ≤ ∑ a ∈ units q, C*‖primeSum t (centre N a+b)‖^2*(Real.log t)^2 := by
      refine sum_le_sum fun a ha => ?_
      have hh := complete (units_mem.mp ha)
      simp only [localTerm,norm_mul,mul_pow]
      convert! mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (sq_nonneg ‖primeSum t (centre N a+b)‖))
        (sq_nonneg (Real.log t)) using 1
      ring
    _ ≤ ∑ a : ZMod q, C*‖primeSum t (centre N a+b)‖^2*(Real.log t)^2 :=
      sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,mul_assoc]
      convert! mul_le_mul_of_nonneg_left (primes_on_arcs hd b ht hqt) hc using 1
      ring

noncomputable def model (t w L : ℕ) (a : ZMod q) (b : ZMod N) :=
  localTerm t a b * smooth t b * triSum t b * conj (kernel w L (centre N a+b))

lemma combine_error {u v r s : ℂ} {A B X Y : ℝ} (ha : ‖u-r‖ ≤ A)
    (hb : ‖v-s‖ ≤ B) (hx : ‖r‖ ≤ X) (hy : ‖v‖ ≤ Y) :
    ‖u*v-r*s‖ ≤ A*Y+X*B := by
  rw [show u*v-r*s = (u-r)*v+r*(v-s) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have := (norm_nonneg _).trans ha
  have := (norm_nonneg _).trans hx
  exact add_le_add (mul_le_mul ha hy (norm_nonneg _) (by assumption))
    (mul_le_mul hx hb (norm_nonneg _) (by assumption))


lemma model_error {t : ℕ} (w L : ℕ) (hd : q ∣ N) (a : ZMod q) (b : ZMod N)
    (hqt : q ≤ t) {R : ℝ} (hr : 1 ≤ R) (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖coeff t w L (centre N a+b)-model t w L a b‖ ≤ 600*q*R*(t:ℝ)^4*L := by
  let k := centre N a+b
  have hq := NeZero.pos q
  have ht := hq.trans_le hqt
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hG : ‖G4 a‖ ≤ 1 := avg_bound fun _ => (phase_norm ..).le
  have h₁ : ‖quartic t k - G4 a*smooth t b‖ ≤ 290*q*R := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (G4 a*quartic t b) _).trans
    rw [← mul_sub,norm_mul]
    have h := quartic_blocks hd a b hqt hb
    push_cast at h
    have he := mul_le_mul hG (smooth_error b ht hb) (norm_nonneg _) zero_le_one
    unfold k
    nlinarith only [he,h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q : (0:ℝ) ≤ q),
      mul_le_mul_of_nonneg_right hq' (show 0 ≤ R by linarith)]
  have h₂ : ‖triSum t k - G2 a*triSum t b‖ ≤ 10*q*R := by
    have h := triangular_blocks hd a b hqt hb
    push_cast at h
    unfold k
    nlinarith only [h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have h₃ : ‖G4 a*smooth t b‖ ≤ (t:ℝ) := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hG (smooth_norm t b) (norm_nonneg _) zero_le_one
  have hh := combine_error h₁ h₂ h₃ (tri_norm t k)
  have h₄ : ‖quartic t k * triSum t k - (G4 a*smooth t b)*(G2 a*triSum t b)‖ ≤
      300*q*R*(t:ℝ)^2 := by
    refine hh.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ (t:ℝ)^2 by nlinarith)
      (show 0 ≤ (q:ℝ)*R by positivity)]
  rw [coeff,binary_split,model,localTerm]
  change ‖quartic t k * (primeSum t k * triSum t k) * conj (kernel w L k) -
      G4 a * G2 a * primeSum t k * smooth t b * triSum t b * conj (kernel w L k)‖ ≤ _
  rw [show quartic t k * (primeSum t k * triSum t k) * conj (kernel w L k) -
      G4 a * G2 a * primeSum t k * smooth t b * triSum t b * conj (kernel w L k) =
      (quartic t k*triSum t k-(G4 a*smooth t b)*(G2 a*triSum t b))*primeSum t k*
        conj (kernel w L k) by ring,norm_mul,norm_mul,Complex.norm_conj]
  convert! mul_le_mul (mul_le_mul h₄ (prime_norm t k) (norm_nonneg _) (by positivity))
    (kernel_norm w L k) (norm_nonneg _) (by positivity) using 1
  ring


noncomputable def fluctuation (t w L q : ℕ) (b : ZMod N) : ℝ :=
  if q ∣ w then ‖smooth t b * kernel w L b‖^2 else ‖smooth t b‖^2 * (2*L:ℝ)^2

lemma fluctuation_nn (t w L q : ℕ) (b : ZMod N) : 0 ≤ fluctuation t w L q b := by
  unfold fluctuation
  split <;> positivity

lemma fluctuation_le (hd : q ∣ N) (t w L : ℕ) (b : ZMod N) (a : ZMod q) :
    ‖model t w L a b‖^2 ≤ ‖localTerm t a b‖^2*(t:ℝ)^4*fluctuation t w L q b := by
  have h : ‖smooth t b‖^2 * ‖kernel w L (centre N a+b)‖^2 ≤ fluctuation t w L q b := by
    rw [fluctuation]
    split
    · rename_i hw
      rw [centre_kernel hd a b hw,norm_mul,mul_pow]
    · gcongr;exact kernel_norm ..
  rw [model,norm_mul,norm_mul,norm_mul,Complex.norm_conj,mul_pow,mul_pow,mul_pow]
  have h' := pow_le_pow_left₀ (norm_nonneg _) (tri_norm t b) 2
  rw [← pow_mul] at h'
  convert! mul_le_mul (mul_le_mul_of_nonneg_left h' (sq_nonneg ‖localTerm t a b‖)) h
    (by positivity) (by positivity) using 1
  ring

lemma fluctuation_energy {t w L : ℕ} (hN : 18*t^4 < N) (ht : 0 < t)
    (hw : L*w < t^4) {q : ℕ} {η : ℝ} (_hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (t:ℝ)^2 * ∑ b : ZMod N, fluctuation t w L q b ≤ 4*N*(L:ℝ)^2*η := by
  by_cases hd : q ∣ w
  · simp only [fluctuation,if_pos hd]
    have hl : (L:ℝ)*w ≤ η*t^4 := by
      rcases h with h|h
      · exact h.2
      · exact le_trans (show (L:ℝ)*w ≤ (t:ℝ)^4 by exact_mod_cast hw.le)
          (le_mul_of_one_le_left (by positivity) h)
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^4 by positivity)
    rw [← mul_assoc,← pow_add]
    have h' := small_kernel (N := N) (t := t) (show L*w < N by omega)
    apply h'.trans
    convert! mul_le_mul_of_nonneg_left hl
      (show (0:ℝ) ≤ 4*N*(L:ℝ)^2 by positivity) using 1;ring
  · have h₁ : 1 ≤ η := h.resolve_left fun hh => hd hh.1
    simp only [fluctuation,if_neg hd,← sum_mul]
    rw [← mul_assoc]
    convert! mul_le_mul (smooth_energy hN ht)
      (show (2*(L:ℝ))^2 ≤ (2*(L:ℝ))^2*η from le_mul_of_one_le_right (by positivity) h₁)
      (by positivity) (by positivity) using 1
    ring


lemma model_at_offset {t : ℕ} (ht : 1 < t) (w L : ℕ) (hd : q ∣ N)
    (hqt : q ≤ t) (b : ZMod N) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖model t w L a b‖^2 ≤
      173400*C*(t:ℝ)^8*fluctuation t w L q b := by
  have hd' := den_pos q (NeZero.pos q)
  have hf := fluctuation_nn t w L q b
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := units q) (fun a _ => fluctuation_le hd t w L b a)) (by positivity)).trans
  rw [← sum_mul,← sum_mul,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hf
  convert! mul_le_mul_of_nonneg_right (local_bound hd b ht hqt) (show 0 ≤ (t:ℝ)^4 by positivity)
    using 1
  ring

noncomputable def baseMass (N t L : ℕ) : ℝ := N*(t:ℝ)^6*L^2
lemma baseMass_nn (N t L : ℕ) : 0 ≤ baseMass N t L := by unfold baseMass;positivity

theorem model_total {t w L : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hd : q ∣ N) (hqt : q ≤ t) {η : ℝ} (hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * (∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) ≤
      693600*C*baseMass N t L*(η/den q) := by
  have h₁ := sum_le_sum (s := univ) fun b _ => model_at_offset ht w L hd hqt b
  rw [← mul_sum,← mul_sum] at h₁
  rw [← mul_div_assoc,le_div_iff₀ (den_pos q (NeZero.pos q)),mul_comm,← mul_assoc]
  apply h₁.trans
  have := C_nonneg
  unfold baseMass
  convert! mul_le_mul_of_nonneg_left (fluctuation_energy hN (by omega) hw hη h)
    (show 0 ≤ 173400*C*(t:ℝ)^6 by positivity) using 1 <;> ring

end Major
namespace Cover
open Products Frequencies Averages Variance Residues Periods Blocks Spread Major
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

lemma phase_sub (k l : ZMod N) (j : ℕ) :
    phase (k-l) j = phase k j * conj (phase l j) := by
  simp [phase,mul_add,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

lemma mean_geom (hd : q ∣ N) (k : ZMod N) :
    ∑ a : ZMod q, wave (range q) id (k-centre N a) = q := by
  simp only [wave,id_eq,phase_sub,centre_phase hd]
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos q))]
  · simp [phase, AddChar.map_zero_eq_one,ZMod.card]
  intro i hi hne
  have he := ortho (NeZero.pos q) (mem_range.mp hi)
  simp only [phase,Nat.cast_zero,zero_mul,AddChar.map_zero_eq_one,one_mul,
    if_neg (Ne.symm hne)] at he
  rw [← mul_sum]
  change phase k i * (∑ a : ZMod q, conj (phase a i)) = 0
  rw [show (∑ a : ZMod q, conj (phase a i)) = 0 from he,mul_zero]

lemma approx (hd : q ∣ N) (k : ZMod N) :
    ∃ a : ZMod q, ‖phase (k-centre N a) 1-1‖ ≤ ‖phase k q-1‖ := by
  have hex : ∃ a : ZMod q, 1 ≤ ‖wave (range q) id (k-centre N a)‖ := by
    by_contra! hh
    have he := (norm_sum_le univ (fun a : ZMod q => wave (range q) id (k-centre N a))
      )
    have h' := he.trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hh a))
    rw [mean_geom hd k,Complex.norm_natCast,sum_const,nsmul_eq_mul,card_univ,ZMod.card,
      mul_one] at h'
    exact lt_irrefl _ h'
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,(le_mul_of_one_le_left (norm_nonneg _) ha).trans ?_⟩
  rw [← norm_mul,wave]
  have he (i : ℕ) : phase (k-centre N a) (id i) = phase (k-centre N a) 1 ^ i :=
    by rw [← phase_mul,one_mul];rfl
  simp_rw [he]
  rw [geom_sum_mul,← phase_mul,one_mul,phase_sub,centre_phase hd]
  simp [show phase a q = 1 by simp [phase,AddChar.map_zero_eq_one]]


omit [NeZero N] in
lemma reduce_centre (hd : q ∣ N) (a : ZMod q) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ ∃ u : ZMod r, IsUnit u ∧ centre N u = centre N a := by
  let d := Nat.gcd a.val q
  let r := q/d
  have hdq : d ∣ q := Nat.gcd_dvd_right ..
  have hd' : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have hal : a.val/d < r := Nat.div_lt_div_of_lt_of_dvd hdq a.val_lt
  have hr : 0 < r := Nat.zero_lt_of_lt hal
  have hrq : r ∣ q := Nat.div_dvd_of_dvd hdq
  have hr' : r*d = q := Nat.div_mul_cancel hdq
  have hrN : r ∣ N := hrq.trans hd
  refine ⟨r,hr,Nat.div_le_self ..,↑(a.val/d),
    (ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_div_gcd_div_gcd hd'),?_⟩
  have he : N/r = d*(N/q) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [Nat.mul_div_cancel' hrN,← mul_assoc,hr',Nat.mul_div_cancel' hd]
  rw [centre,centre,ZMod.val_natCast,Nat.mod_eq_of_lt hal,he,← mul_assoc,
    Nat.div_mul_cancel (show d ∣ a.val from Nat.gcd_dvd_left ..)]

noncomputable def offsets (N t R : ℕ) [NeZero N] :=
  univ.filter fun b : ZMod N => (t:ℝ)^4*‖phase b 1-1‖ ≤ (R:ℝ)

noncomputable def piece (N t R q : ℕ) [NeZero N] : Finset (ZMod N) :=
  if h : q = 0 then ∅ else
    have : NeZero q := ⟨h⟩
    (offsets N t R ×ˢ units q).image fun u => centre N u.2+u.1

lemma piece_eq (t R : ℕ) : piece N t R q =
    (offsets N t R ×ˢ units q).image fun u => centre N u.2+u.1 := by
  rw [piece,dif_neg (NeZero.ne q)]

lemma cover {t H : ℕ} (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    arcs N t H ⊆ (Icc 1 (24*H^7)).biUnion (fun d => piece N t (216*H^15) d) := by
  classical
  intro k hk
  obtain ⟨q,hq,h⟩ := (mem_filter.mp hk).2
  have : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  obtain ⟨a,ha⟩ := approx (hd q hq) k
  obtain ⟨r,hr,hr',u,hu,he⟩ := reduce_centre (hd q hq) a
  have : NeZero r := ⟨hr.ne'⟩
  refine mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hr'.trans (mem_Icc.mp hq).2⟩,?_⟩
  rw [piece_eq]
  refine mem_image.mpr ⟨(k-centre N a,u),mem_product.mpr ⟨?_,units_mem.mpr hu⟩,?_⟩
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    push_cast
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans h
  · simp [he]


lemma offset_large {t R D : ℕ} (ht : 0 < t) (hD : 2*R*D ≤ t^4)
    (b : ZMod N) (hb : b ∈ offsets N t R) :
    (D:ℝ) ≤ 2*‖wave (range D) id b‖ := by
  have he := (mem_filter.mp hb).2
  have hh (j : ℕ) (hj : j ∈ range D) : ‖phase b j - 1‖ ≤ 1/2 := by
    have hs := telescoping (phase_norm b 1) j
    rw [← phase_mul,one_mul] at hs
    apply hs.trans
    have h : 2*(R:ℝ)*j ≤ (t:ℝ)^4 := by
      exact_mod_cast (Nat.mul_le_mul_left (2*R) (mem_range.mp hj).le).trans hD
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^4 by positivity)
    nlinarith only [h,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have h₁ : ‖wave (range D) id b - (D:ℂ)‖ ≤ D*(1/2:ℝ) := by
    rw [wave,show (D:ℂ) = ∑ _ ∈ range D, (1:ℂ) by simp,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum hh
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (D:ℂ) (wave (range D) id b) 0
  rw [sub_zero,sub_zero,norm_sub_rev,Complex.norm_natCast] at h₂
  linarith

lemma offset_count {t R : ℕ} (hN : 18*t^4 < N) (hr : 0 < R) (ht : 2*R ≤ t^4) :
    (#(offsets N t R):ℝ)*(t:ℝ)^4 ≤ 16*N*R := by
  let D := t^4/(2*R)
  have hd : 2*R*D ≤ t^4 := Nat.mul_div_le ..
  have hd' : t^4 ≤ 2*(2*R)*D := twice_floor (by omega) ht
  have hD : 0 < D := (Nat.le_div_iff_mul_le (by omega : 0 < 2*R)).mpr (by simpa)
  have ht' : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at ht;omega
  have h' : D < N := (Nat.div_le_self ..).trans_lt (by omega)
  have h₁ : (#(offsets N t R):ℝ)*D^2 ≤ 4*(N*D:ℝ) := by
    calc
      _ = ∑ _ ∈ offsets N t R, (D:ℝ)^2 := by simp
      _ ≤ ∑ b ∈ offsets N t R, 4*‖wave (range D) id b‖^2 := by
        refine sum_le_sum fun b hb => ?_
        have h := pow_le_pow_left₀ (by positivity) (offset_large ht' hd b hb) 2
        rwa [mul_pow,show (2:ℝ)^2=4 by norm_num] at h
      _ ≤ ∑ b : ZMod N, 4*‖wave (range D) id b‖^2 :=
        sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = _ := by
        rw [← mul_sum,target_energy (S := range D) (fun i hi => (mem_range.mp hi).trans h'),card_range]
  have h₂ : (#(offsets N t R):ℝ)*D ≤ 4*N := by
    apply le_of_mul_le_mul_right _ (show 0 < (D:ℝ) by positivity)
    rw [mul_assoc,mul_assoc,← sq]
    exact h₁
  have h₃ : (t:ℝ)^4 ≤ 2*(2*(R:ℝ))*D := by exact_mod_cast hd'
  apply (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (#(offsets N t R):ℝ))).trans
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg R : (0:ℝ) ≤ R)]



lemma sum_cover {α β : Type} [DecidableEq β] {s : Finset β} (I : Finset α)
    (U : α → Finset β) (h : s ⊆ I.biUnion U) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s, f b ≤ ∑ i ∈ I, ∑ b ∈ U i, f b := by
  classical
  apply (sum_le_sum_of_subset_of_nonneg h (fun b _ _ => hf b)).trans
  clear h
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have h₁ : (∑ b ∈ U i ∪ I.biUnion U, f b) + (∑ b ∈ U i ∩ I.biUnion U, f b) =
        (∑ b ∈ U i, f b) + (∑ b ∈ I.biUnion U, f b) := sum_union_inter
    have h₂ := sum_nonneg (s := U i ∩ I.biUnion U) fun b _ => hf b
    linarith

lemma sum_over_image {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  simpa only [sum_singleton] using sum_cover s (fun a => {g a})
    (s := s.image g) (by intro b hb; obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
                         exact mem_biUnion.mpr ⟨a,ha,mem_singleton_self _⟩) hf

lemma cost {t w L R : ℕ} (hd : q ∣ N) (hqt : q ≤ t) (hr : 0 < R) :
    ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
     2*(∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) +
     2*#(offsets N t R)*q*(600*q*R*(t:ℝ)^4*L)^2 := by
  rw [piece_eq]
  apply (sum_over_image _ _ (fun _ => sq_nonneg _)).trans
  let E := 600*q*R*(t:ℝ)^4*L
  calc
    _ ≤ ∑ x ∈ offsets N t R ×ˢ units q, (2*‖model t w L x.2 x.1‖^2 + 2*E^2) := by
      apply sum_le_sum
      rintro ⟨b,a⟩ hab
      have hb := (mem_filter.mp (mem_product.mp hab).1).2
      have he := model_error w L hd a b hqt (show 1 ≤ (R:ℝ) by exact_mod_cast hr) hb
      have hh : ‖coeff t w L (centre N a+b)‖ ≤ ‖model t w L a b‖+E := by
        have h := norm_sub_le_norm_sub_add_norm_sub (coeff t w L (centre N a+b)) (model t w L a b) 0
        rw [sub_zero,sub_zero] at h
        exact h.trans (by rw [add_comm];exact add_le_add le_rfl he)
      apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
      change _ ≤ 2*‖model t w L a b‖^2 + 2*E^2
      nlinarith only [sq_nonneg (‖model t w L a b‖-E)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_product,sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_univ_sum_of_nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      have hc : #(units q) ≤ q := (card_le_univ _).trans_eq (ZMod.card q)
      calc
        _ = 2*#(offsets N t R)*#(units q)*E^2 := by ring
        _ ≤ _ := by unfold E;gcongr


noncomputable def remainder (Q R t : ℕ) : ℝ :=
  11520000*(Q:ℝ)^3*(R:ℝ)^3*(Real.log t)^2/(t:ℝ)^2

lemma piece_bound {t w L R Q : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hw : L*w < t^4)
    (hd : q ∣ N) (hqQ : q ≤ Q) (hQt : Q ≤ t) (hr : 0 < R) (hr' : 2*R ≤ t^4)
    {η : ℝ} (hη : 0 ≤ η) (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(η/den q)+remainder Q R t) := by
  apply (mul_le_mul_of_nonneg_left (cost hd (hqQ.trans hQt) hr) (sq_nonneg _)).trans
  rw [mul_add,mul_add (baseMass ..)]
  apply add_le_add
  · convert! mul_le_mul_of_nonneg_left (model_total hN ht hw hd (hqQ.trans hQt) hη h)
      (show (0:ℝ) ≤ 2 by norm_num) using 1 <;>ring
  unfold remainder baseMass
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hh := mul_le_mul (offset_count hN hr hr') (pow_le_pow_left₀
    (Nat.cast_nonneg q : (0:ℝ) ≤ q) (Nat.cast_le.mpr hqQ) 3) (by positivity) (by positivity)
  convert! mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 720000*(R:ℝ)^2*(t:ℝ)^6*(L:ℝ)^2*(Real.log t)^2 by positivity) using 1 <;> ring


noncomputable def eta (K q : ℕ) : ℝ := if q ≤ K then 1/(K:ℝ) else 1

lemma eta_nn (K q : ℕ) : 0 ≤ eta K q := by unfold eta;split <;> positivity

theorem major_sum_bound {t w L H K : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hQt : 24*H^7 ≤ t) (hH : 0 < H)
    (hr : 2*(216*H^15) ≤ t^4) (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    (Real.log t)^2 * ∑ k ∈ arcs N t H, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(∑ q ∈ Icc 1 (24*H^7), eta K q/den q)+
        ↑(24*H^7:ℕ)*remainder (24*H^7) (216*H^15) t) := by
  let Q := 24*H^7
  let R := 216*H^15
  have he (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (q ∣ w ∧ (L:ℝ)*w ≤ eta K q*t^4) ∨ 1 ≤ eta K q := by
    rw [eta]
    split
    · rename_i h
      left
      refine ⟨hwK q (mem_Icc.mp hq).1 h,?_⟩
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      exact_mod_cast hL
    · exact Or.inr le_rfl
  have hc := sum_cover _ _ (cover (H := H) (t := t) hd)
    (f := fun k => ‖coeff t w L k‖^2) (fun _ => sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, baseMass N t L*(1387200*C*(eta K q/den q)+remainder Q R t) := by
      apply sum_le_sum
      intro q hq
      have : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
      exact piece_bound hN ht hw (hd q hq) (mem_Icc.mp hq).2 hQt
        (by positivity) hr (eta_nn ..) (he q hq)
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.add_sub_cancel]

end Cover
namespace Tail
open Products Frequencies Averages Variance Residues Periods Blocks Spread Major Cover
open Filter Topology
variable {N : ℕ} [NeZero N]

noncomputable def gain (K : ℕ) := (K:ℝ)^((1:ℝ)/112)
noncomputable def series := ∑' j : ℕ, 1/(j:ℝ)^(1+(1:ℝ)/112)
lemma series_nn : 0 ≤ series := tsum_nonneg (fun _ => by positivity)
lemma gain_pos {K : ℕ} (hk : 0 < K) : 0 < gain K := by unfold gain;positivity

lemma gain_pow (K : ℕ) : gain K ^ 112 = K := by
  rw [gain,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma gain_mono : Monotone gain := by
  intro x y h
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

lemma gain_ge {K : ℕ} (h : 0 < K) : 1 ≤ gain K := by
  simpa [gain] using gain_mono (show 1 ≤ K from h)

lemma eta_le {q K : ℕ} (hq : 0 < q) (hK : 0 < K) :
    gain K * eta K q ≤ gain q := by
  rw [eta]
  split
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have hk : gain K ≤ K := by
      rw [gain]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ (K:ℝ) by exact_mod_cast hK) (show (1:ℝ)/112 ≤ 1 by norm_num)
    exact hk.trans (le_mul_of_one_le_left (by positivity) (gain_ge hq))
  · rename_i h
    rw [mul_one]
    exact gain_mono (by omega)

lemma sum_eta {K : ℕ} (hK : 0 < K) (Q : ℕ) :
    gain K * (∑ q ∈ Icc 1 Q, eta K q / den q) ≤ series := by
  rw [mul_sum]
  apply le_trans _ ((Real.summable_one_div_nat_rpow.mpr
    (show 1 < (1+(1:ℝ)/112) by norm_num)).sum_le_tsum (Icc 1 Q) (fun _ _ => by positivity))
  refine sum_le_sum fun q hq => ?_
  have hp := (mem_Icc.mp hq).1
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hp)
  have hd : den q = gain q*((q:ℝ)^(1+(1:ℝ)/112)) := by
    rw [den,root,gain,← Real.rpow_add hq']
    rw [← Real.rpow_one (q:ℝ)]
    exact (by
      conv_lhs => rhs; rw [Real.rpow_one]
      conv_rhs => lhs; rw [Real.rpow_one]
      rw [← Real.rpow_add hq']
      congr 1
      norm_num)
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_right (eta_le hp hK) (den_pos q hp).le).trans
  rw [hd, div_mul_eq_div_div, div_self (gain_pos hp).ne']


def Q (m : ℕ) := 24*(m^20)^7
def R (m : ℕ) := 216*(m^20)^15
def costConst : ℕ := 11520000*24^4*216^3*4

lemma size_conditions {m t : ℕ} (hm : 1 ≤ m) (h : 432*m^1462 ≤ t) :
    64*(m^20)^4 ≤ t ∧ Q m ≤ t ∧ 2*R m ≤ t^4 := by
  simp only [Q,R,← pow_mul]
  have h₁ := Nat.pow_le_pow_right hm (show 20*4 ≤ 1462 by decide)
  have h₂ := Nat.pow_le_pow_right hm (show 20*7 ≤ 1462 by decide)
  have h₃ := Nat.pow_le_pow_right hm (show 20*15 ≤ 1462 by decide)
  have := Nat.le_self_pow (by decide : 4 ≠ 0) t
  omega

lemma remainder_small {m t : ℕ} (ht : 1 < t) (h : 432*m^1462 ≤ t)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (htg : costConst*G ≤ t) :
    G*(Q m:ℝ)*remainder (Q m) (R m) t ≤ 1 := by
  have h' : (m:ℝ)^1462 ≤ t := by exact_mod_cast (show m^1462 ≤ t by omega)
  have hlog := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  rw [remainder,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ G*(Q m:ℝ)*(11520000*(Q m:ℝ)^3*(R m:ℝ)^3*(2*(m:ℝ))^2) := by gcongr
    _ = costConst*G*(m:ℝ)^1462 := by
      unfold Q R costConst
      push_cast
      ring
    _ ≤ _ := by rw [sq];exact mul_le_mul htg h' (by positivity) (by positivity)

lemma log_factor {m t : ℕ} (ht : 1 < t) (hm : 1 ≤ m) (hl : Real.log t ≤ 2*m) :
    17+16*Real.log (2*(t:ℝ)^2) ≤ 100*m := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith

lemma minor_small {t m : ℕ} (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G δ : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (he : ((m^20:ℕ):ℝ)*δ^8 ≤ 1024*(t:ℝ)^8) :
    G*(Real.log t)^2*4*δ^2*(17+16*Real.log (2*t^2)) ≤ (t:ℝ)^2 := by
  push_cast at he
  have hδ : (m:ℝ)^5*δ^2 ≤ 6*(t:ℝ)^2 := by
    by_contra! h'
    have hh := pow_lt_pow_left₀ h' (by positivity) (by decide : (4:ℕ) ≠ 0)
    nlinarith only [hh,he,show (0:ℝ) ≤ (t:ℝ)^8 by positivity]
  have ht' := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ G*(2*(m:ℝ))^2*4*δ^2*(100*m) := by
      apply (mul_le_mul_of_nonneg_left (log_factor ht hm hl) (by positivity)).trans
      gcongr
    _ = (9600*G)*((m:ℝ)^3*δ^2)/6 := by ring
    _ ≤ (m:ℝ)*((m:ℝ)^4*δ^2)/6 := by gcongr;norm_num
    _ = (m:ℝ)^5*δ^2/6 := by ring
    _ ≤ _ := by linarith


noncomputable def bound := 1387200*C*series+2

lemma bound_pos : 0 < bound := by
  have := C_nonneg
  have := series_nn
  unfold bound;positivity

lemma minor_total {t m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (hs : 64*(m^20)^4 ≤ t) (w L : ℕ) :
    G * (Real.log t)^2 * ∑ k ∈ (arcs N t (m^20))ᶜ, ‖coeff t w L k‖^2 ≤ baseMass N t L := by
  obtain ⟨δ,_,he,hc⟩ := outside hN hs (by positivity) w L
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans
  unfold baseMass
  convert! mul_le_mul_of_nonneg_right (minor_small ht hm hl hg hmg he)
    (show 0 ≤ (N:ℝ)*t^4*L^2 by positivity) using 1 <;> ring

theorem total {t w L K m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hd : ∀ q ∈ Icc 1 (Q m), q ∣ N)
    (hm : 1 ≤ m) (hs : 432*m^1462 ≤ t) (hl : Real.log t ≤ 2*m)
    (hmg : 9600*gain K ≤ m) (htg : costConst*gain K ≤ t) :
    gain K*(Real.log t)^2*(∑ k : ZMod N, ‖coeff t w L k‖^2) ≤ baseMass N t L*bound := by
  obtain ⟨hs₁,hs₂,hs₃⟩ := size_conditions hm hs
  have hg := (gain_pos hK).le
  have h₁ := major_sum_bound hN ht hw hK hwK hL hs₂ (by positivity) hs₃ hd
  have h₂ := minor_total hN ht hm hl hg hmg hs₁ w L
  have h₃ := remainder_small ht hs hl hg htg
  have h₄ := sum_eta hK (Q m)
  have hc := C_nonneg
  have h₅ := add_le_add (mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1387200*C by positivity)) h₃
  rw [← sum_add_sum_compl (arcs N t (m^20)),mul_add]
  have hh := mul_le_mul_of_nonneg_left h₁ hg
  rw [← mul_assoc] at hh
  apply (add_le_add hh h₂).trans
  unfold bound
  unfold Q R at h₅
  convert! add_le_add_left (mul_le_mul_of_nonneg_left h₅ (baseMass_nn N t L)) (baseMass N t L)
    using 1 <;> ring

lemma large_log (G : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ 432*m^1462 ≤ t ∧ Real.log t ≤ 2*m ∧
      9600*G ≤ m ∧ costConst*G ≤ t := by
  have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1462 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hh := he.eventually (gt_mem_nhds (show (0:ℝ) < 1/432 by norm_num))
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hh,hl.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop (9600*G+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (costConst*G)),
    eventually_gt_atTop 1] with t ht h₂ h₃ h₄ ht'
  simp only [Function.comp_apply, one_mul,add_zero] at ht h₂ h₃
  have h := Nat.lt_floor_add_one (Real.log t)
  have h' := Nat.floor_le (show 0 ≤ Real.log t by linarith)
  refine ⟨⌊Real.log t⌋₊,?_,?_,by linarith,by linarith,h₄⟩
  · exact_mod_cast (show 1 ≤ (⌊Real.log t⌋₊:ℝ) by linarith)
  · have ha := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp ht
    have hb := pow_le_pow_left₀ (by positivity) h' 1462
    exact_mod_cast (show 432*(⌊Real.log t⌋₊:ℝ)^1462 ≤ t by linarith only [ha,hb])


noncomputable def loss (w : ℕ) : ℝ :=
  65536*(((2*w:ℕ):ℝ)/((2*w).totient:ℝ))^47

lemma loss_pos {w : ℕ} (hw : 0 < w) : 0 < loss w := by
  have := Nat.totient_pos.mpr (show 0 < 2*w by omega)
  unfold loss
  positivity

lemma loss_log {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, loss w*Real.log t ≤ t := by
  have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hp := loss_pos hw
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < 1/loss w by positivity)),
    eventually_gt_atTop 0] with t ht ht'
  simp only [Function.comp_apply,one_mul,add_zero,pow_one] at ht
  linarith [(div_lt_div_iff₀ (by positivity) hp).mp ht]


lemma threshold {w : ℕ} (hw : 0 < w) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ≤ 15*t^4 → a n ^ (4*k+1) ≤ n^k →
      (a n : ℝ) ≤ t/(loss w*Real.log t) := by
  let C := (15:ℝ)^k*(loss w)^(4*k+1)
  have hd := loss_pos hw
  have hc : 0 < C := by unfold C;positivity
  have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (4*k+1) one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < 1/C by positivity)),
    eventually_gt_atTop 1] with t ht ht'
  intro n hn ha
  simp only [Function.comp_apply,one_mul,add_zero] at ht
  have hg := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht')
  have hh := (div_lt_div_iff₀ (by positivity) hc).mp ht
  have hb : (a n:ℝ)^(4*k+1) ≤ ((15:ℝ)*t^4)^k :=
    by exact_mod_cast ha.trans (Nat.pow_le_pow_left hn _)
  rw [le_div_iff₀ (by positivity)]
  have h : ((a n:ℝ)*(loss w*Real.log t))^(4*k+1) ≤ (t:ℝ)^(4*k+1) := by
    calc
      _ ≤ ((15:ℝ)*t^4)^k*(loss w*Real.log t)^(4*k+1) := by rw [mul_pow];gcongr
      _ = ((Real.log t)^(4*k+1)*C)*((t:ℝ)^4)^k := by unfold C;ring
      _ ≤ (1*(t:ℝ))*((t:ℝ)^4)^k := mul_le_mul_of_nonneg_right hh.le (by positivity)
      _ = _ := by ring
  by_contra! h'
  exact (pow_lt_pow_left₀ h' (by positivity) (by omega : 4*k+1 ≠ 0)).not_ge h

lemma surplus {w t : ℕ} (hw : 0 < w) (ht : 1 < t)
    (L : ℕ) :
    32768*((2*w:ℕ):ℝ)^47*((L:ℝ)*(t/(loss w*Real.log t))+(L:ℝ)*t/(loss w*Real.log t))*Real.log t ≤
      (L:ℝ)*t*((2*w).totient:ℝ)^47 := by
  have hg := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  have hd := loss_pos hw
  have hm := Nat.totient_pos.mpr (show 0 < 2*w by omega)
  calc
    _ ≤ 32768*((2*w:ℕ):ℝ)^47*(2*((L:ℝ)*t/(loss w*Real.log t)))*Real.log t := by
      gcongr;exact le_of_eq (by ring)
    _ = _ := by unfold loss;field_simp;ring

lemma cancel {t L w K s : ℕ} (ht : 1 < t) (hw : 0 < w) (hL : 0 < L)
    (h : gain K*(Real.log t)^2*((N:ℝ)*s*(L*t/(loss w*Real.log t))^2) ≤
      baseMass N t L*bound) :
    gain K*s ≤ (t:ℝ)^4*(loss w)^2*bound := by
  have hg := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  have hd := loss_pos hw
  have := NeZero.pos N
  apply le_of_mul_le_mul_left _
    (show 0 < (N:ℝ)*L^2*t^2/(loss w)^2 by positivity)
  unfold baseMass at h
  convert! h using 1 <;> field_simp

theorem scaled_count (k : ℕ) {K w : ℕ} (hK : 0 < K) (hw : 0 < w)
    (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ^ (4*k+1) ≤ n^k) →
      gain K*#S ≤ (t:ℝ)^4*(loss w)^2*bound := by
  filter_upwards [large_log (gain K),threshold hw k,all_variance hw,
    eventually_gt_atTop (64*w*K),eventually_gt_atTop 1] with t hm hl hv ht ht'
  intro S hS
  obtain ⟨m,hm,hs,hlog,hmg,htg⟩ := hm
  let N := (18*t^4+1)*(Q m).factorial
  have hN : 18*t^4 < N := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have : NeZero N := ⟨(Nat.zero_lt_of_lt hN).ne'⟩
  have hd (q : ℕ) (hq : q ∈ Icc 1 (Q m)) : q ∣ N :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2) _
  let L := 64*t^3
  have hp : 0 < L := by unfold L;positivity
  have hL : L*w*K < t^4 := by
    unfold L
    convert! Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < t^3) using 1 <;> ring
  have hL' : L*w < t^4 := (Nat.le_mul_of_pos_right _ hK).trans_lt hL
  have hu := total hN ht' hL' hK hwK hL.le hd hm hs hlog hmg htg
  have := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht')
  have := loss_pos hw
  have hb := hv (t/(loss w*Real.log t)) hN (le_refl L) hL'
    (S := S) (fun n hn => ⟨(hS n hn).1,(hS n hn).2.1,hl n (hS n hn).2.1 (hS n hn).2.2⟩)
    (by positivity) (surplus hw ht' L)
  exact cancel ht' hw hp ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg (gain_pos hK).le (sq_nonneg _))).trans hu)

end Tail
namespace Factorial
open Tail Filter Topology

lemma find_A (u : ℝ) : ∃ A : ℕ, 0 < A ∧ u ≤ harmonic A := by
  obtain ⟨A,hA⟩ := exists_nat_gt (Real.exp u)
  have hp := (Real.exp_pos u).trans hA
  refine ⟨A,Nat.cast_pos.mp hp,le_trans ?_ (log_add_one_le_harmonic A)⟩
  have h := Real.log_le_log (Real.exp_pos _) hA.le
  rw [Real.log_exp] at h
  exact h.trans (Real.log_le_log hp (by exact_mod_cast Nat.le_succ A))

lemma harmonic_sum (A : ℕ) : ∑ i ∈ Icc 1 A, 1/(i:ℝ) = harmonic A := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

lemma large_primes {A K : ℕ} (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ A < p ∧ p ≤ K) :
    (∑ p ∈ P, 1/(p:ℝ))*(harmonic A:ℝ) ≤ 1+Real.log ↑(K*A) := by
  let s := P ×ˢ Icc 1 A
  let f (u : ℕ × ℕ) := u.1*u.2
  have hi : Set.InjOn f s := by
    rintro ⟨p,i⟩ h ⟨q,j⟩ h' he
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨h₃,h₄⟩ := mem_product.mp h'
    obtain ⟨pp,pa,_⟩ := hp p h₁
    obtain ⟨pq,qa,_⟩ := hp q h₃
    change p*i = q*j at he
    have hd : p ∣ q*j := ⟨i,he.symm⟩
    have hn : ¬ p ∣ j := fun hj =>
      (lt_of_le_of_lt (mem_Icc.mp h₄).2 pa).not_ge (Nat.le_of_dvd (mem_Icc.mp h₄).1 hj)
    have he' := (Nat.prime_dvd_prime_iff_eq pp pq).mp ((pp.dvd_mul.mp hd).resolve_right hn)
    subst q
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp.pos he)
  have hs : s.image f ⊆ Icc 1 (K*A) := by
    intro n hn
    obtain ⟨⟨p,i⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨pp,_,pk⟩ := hp p h₁
    exact mem_Icc.mpr ⟨Nat.mul_pos pp.pos (mem_Icc.mp h₂).1,Nat.mul_le_mul pk (mem_Icc.mp h₂).2⟩
  calc
    _ = ∑ n ∈ s.image f, 1/(n:ℝ) := by
      rw [sum_image hi,← harmonic_sum, sum_mul_sum]
      simp only [s,sum_product,f,Nat.cast_mul,one_div,mul_inv]
    _ ≤ ∑ n ∈ Icc 1 (K*A), 1/(n:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := by rw [harmonic_sum]; exact harmonic_le_one_add_log _

lemma euler (m : ℕ) (hm : 0 < m) :
    Real.log ((m:ℝ)/m.totient) =
      ∑ p ∈ m.primeFactors, Real.log ((p:ℝ)/((p-1:ℕ):ℝ)) := by
  have hp (p : ℕ) (h : p ∈ m.primeFactors) : 0 < p-1 :=
    (Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp h).1.one_lt)
  have hφ := Nat.totient_pos.mpr hm
  have he : (m:ℝ)/m.totient = ∏ p ∈ m.primeFactors, (p:ℝ)/((p-1:ℕ):ℝ) := by
    rw [prod_div_distrib,div_eq_div_iff (by positivity)
      (prod_ne_zero_iff.mpr fun p h => Nat.cast_ne_zero.mpr (hp p h).ne'),mul_comm _ (m.totient:ℝ)]
    have hh := congrArg (fun n : ℕ => (n:ℝ)) (Nat.totient_mul_prod_primeFactors m).symm
    simp only [Nat.cast_mul,Nat.cast_prod] at hh
    exact hh
  rw [he,Real.log_prod]
  exact fun p h => div_ne_zero (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp h).1.ne_zero)
    (Nat.cast_ne_zero.mpr (hp p h).ne')


lemma log_factor_le {p : ℕ} (h : p.Prime) :
    Real.log ((p:ℝ)/((p-1:ℕ):ℝ)) ≤ 2*(1/(p:ℝ)) := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  rw [Nat.cast_sub h.pos,Nat.cast_one]
  have hp₁ : 0 < (p:ℝ) - 1 := by linarith
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith

lemma harmonic_total {A K : ℕ} (hK : 2 ≤ K) (hA : 0 < A)
    (J : ℕ) (hJ : 2*J ≤ (harmonic A:ℝ)) :
    (2:ℝ)*J*(∑ p ∈ (2*K.factorial).primeFactors, 1/(p:ℝ)) ≤
      2*J*(harmonic A:ℝ)+1+Real.log A+Real.log K := by
  let P := (2*K.factorial).primeFactors
  have h₂ : ∑ p ∈ P with ¬ A < p, 1/(p:ℝ) ≤ harmonic A := by
    rw [← harmonic_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.pos,by omega⟩
  have h₃ := large_primes (K := K) (A := A) (P.filter fun p => A < p) (by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    obtain ⟨pp,hp,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨pp,ha,?_⟩
    rcases pp.dvd_mul.mp hp with h|h
    · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans hK
    · exact pp.dvd_factorial.mp h)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hJ
    (sum_nonneg (s := P.filter fun p => A < p) (f := fun p : ℕ => 1/(p:ℝ)) (fun _ _ => by positivity))
  have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*(J:ℝ))
  rw [← sum_filter_add_sum_filter_not P (fun p => A < p)]
  linarith only [h₃,h₄,h₅]

noncomputable def ratio (K : ℕ) := ((2*K.factorial:ℕ):ℝ)/((2*K.factorial).totient:ℝ)

lemma ratio_pos (K : ℕ) : 0 < ratio K := by
  have := Nat.factorial_pos K
  have := Nat.totient_pos.mpr (by positivity : 0 < 2*K.factorial)
  unfold ratio;positivity

theorem ratio_growth (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 2 ≤ K → (ratio K)^J ≤ c*K := by
  obtain ⟨A,hA,hJ⟩ := find_A (2*J)
  refine ⟨Real.exp (2*J*(harmonic A:ℝ)+1+Real.log A), Real.exp_pos _, ?_⟩
  intro K hK
  have hK' : (0:ℝ) < K := by positivity
  have := Nat.factorial_pos K
  have h₁ := harmonic_total hK hA J hJ
  have h₂ := sum_le_sum (s := (2*K.factorial).primeFactors) fun p hp =>
    log_factor_le (Nat.mem_primeFactors.mp hp).1
  rw [← mul_sum,← euler _ (by positivity)] at h₂
  have ht : Real.log ((ratio K)^J) ≤ (2*J*(harmonic A:ℝ)+1+Real.log A)+Real.log K := by
    rw [Real.log_pow,ratio]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  have hp := ratio_pos K
  have ht' := Real.exp_le_exp.mpr ht
  rwa [Real.exp_log (by positivity),Real.exp_add,Real.exp_log hK'] at ht'


lemma choose_K {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ (loss K.factorial)^2*bound ≤ ε*gain K := by
  obtain ⟨c,hc,hr⟩ := ratio_growth (94*224)
  let D := (65536:ℝ)^2*bound
  have hd : 0 < D := by have := bound_pos; unfold D;positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (D^224*c/ε^224)
  let K := k+2
  have hK : 2 ≤ K := by omega
  have hg := gain_pos (show 0 < K by omega)
  have hp : D^224*c ≤ ε^224*K := by
    have h' := (div_lt_iff₀ (by positivity)).mp hk
    have hk' : (k:ℝ) ≤ K := by exact_mod_cast (show k ≤ K by omega)
    exact h'.le.trans (by rw [mul_comm];gcongr)
  refine ⟨K,hK,?_⟩
  have hh : (D*ratio K^94)^224 ≤ (ε*gain K)^224 := by
    calc
      _ = D^224*ratio K^(94*224) := by rw [mul_pow,pow_mul]
      _ ≤ D^224*(c*K) := mul_le_mul_of_nonneg_left (hr K hK) (by positivity)
      _ ≤ ε^224*(K:ℝ)^2 := by rw [← mul_assoc,sq (K:ℝ),← mul_assoc];gcongr
      _ = _ := by rw [mul_pow,show (224:ℕ)=112*2 by decide,pow_mul (gain K),gain_pow]
  have hle : D*ratio K^94 ≤ ε*gain K := by
    by_contra! h
    exact (pow_lt_pow_left₀ h (by positivity) (by decide : (224:ℕ) ≠ 0)).not_ge hh
  change (65536*ratio K^47)^2*bound ≤ _
  convert! hle using 1
  unfold D
  ring

theorem sparse_in_box (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ^ (4*k+1) ≤ n^k) →
      (#S:ℝ) ≤ ε*(t:ℝ)^4 := by
  obtain ⟨K,hK,h⟩ := choose_K he
  have hK' : 0 < K := by omega
  filter_upwards [scaled_count k hK' (Nat.factorial_pos K) (fun _ h₁ h₂ => Nat.dvd_factorial h₁ h₂)]
    with t ht
  intro S hS
  apply le_of_mul_le_mul_left _ (gain_pos hK')
  apply (ht S hS).trans
  rw [mul_assoc,show gain K*(ε*(t:ℝ)^4) = (t:ℝ)^4*(ε*gain K) by ring]
  exact mul_le_mul_of_nonneg_left h (by positivity)


noncomputable def bad (k n : ℕ) := (range n).filter fun i => a i ^ (4*k+1) ≤ i^k

lemma choose_box {T n : ℕ} (hT : 3 ≤ T) (h : 3*T^4 ≤ n) :
    ∃ t, T ≤ t ∧ 3*t^4 ≤ n ∧ n ≤ 15*t^4 := by
  obtain ⟨t,_,hl,hu⟩ := floor_aux (fun i => 3*i^4) (by decide)
    (fun i => Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_succ_self i)
      (by decide)) (by decide)) n n (by
        have := Nat.le_self_pow (by decide : 4 ≠ 0) n;omega)
  have ht : T ≤ t := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show t+1 ≤ T from hh) 4
    omega
  refine ⟨t,ht,hl,?_⟩
  have hw := Nat.pow_le_pow_left (show 3*(t+1) ≤ 4*t by omega) 4
  nlinarith only [hu,hw,Nat.zero_le (t^4)]

lemma interval_count (k : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ B : ℝ, ∀ n : ℕ, (#(bad k n):ℝ) ≤ B+ε*n := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (sparse_in_box k he)
  let T := b+3
  refine ⟨↑(3*T^4:ℕ),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 3*T^4 ≤ n
    · obtain ⟨t,ht,hl,hu⟩ := choose_box (show 3 ≤ T by omega) h
      have ht' : 0 < t := by omega
      have hl' : 2*t^4 < n := by
        have : 0 < t^4 := by positivity
        omega
      let s := bad k n \ bad k (2*t^4)
      have hs : ∀ i ∈ s, 2*t^4 ≤ i ∧ i ≤ 15*t^4 ∧ a i ^ (4*k+1) ≤ i^k := by
        intro i hi
        replace hi := mem_sdiff.mp hi
        simp only [bad,mem_filter,mem_range] at hi
        exact ⟨by omega,by omega,hi.1.2⟩
      have hc := hb t (by omega) s hs
      have hd := ih (2*t^4) hl'
      have hm : (#(bad k n):ℝ) ≤ #(bad k (2*t^4))+(#s:ℝ) := by
        exact_mod_cast (show #(bad k n) ≤ #(bad k (2*t^4))+#s by
          unfold s;rw [add_comm];exact card_le_card_sdiff_add_card)
      have he' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) he.le
      push_cast at he' hd ⊢
      linarith
    · have hh : (#(bad k n):ℝ) ≤ ((3*T^4:ℕ):ℝ) :=
        Nat.cast_le.mpr ((card_filter_le ..).trans ((card_range n).le.trans (by omega)))
      exact hh.trans (le_add_of_nonneg_right (by positivity))

theorem growth_density (k : ℕ) :
    Tendsto (fun n : ℕ => (#(bad k n):ℝ)/n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨B,hB⟩ := interval_count k (half_pos he)
  have hh : Tendsto (fun n : ℕ => B/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  have hlt := (div_lt_iff₀ (show 0 < (n:ℝ) by positivity)).mp hn
  linarith [hB n]

theorem density_zero :
    Tendsto (fun n : ℕ => (#{i ∈ range n | a i ≤ 1}:ℝ)/n) atTop (𝓝 0) := by
  simpa only [bad,Nat.mul_zero,Nat.zero_add,pow_one,pow_zero] using growth_density 0

end Factorial
namespace Bilinear
open Products Frequencies Averages Variance Residues Periods Blocks
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

noncomputable def bil (A B : Finset ℕ) (k : ZMod m) :=
  ∑ u ∈ A, ∑ v ∈ B, phase k (u*v)
noncomputable def geom (D : ℕ) (k : ZMod m) := wave (range D) id k

lemma phase_sym (k : ZMod m) (u v : ℕ) :
    phase k (u*v) = phase (u:ZMod m) ((v:ZMod m)*k).val := by
  simp [phase]
  ring

lemma small_inj {S : ℕ} {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) {x y : ℕ} (hx : x ≤ y) (hy : y ≤ x+S)
    (he : (x:ZMod m)*k = y*k) : y ≤ x := by
  by_contra! hn
  have h : phase k 1 ≠ 1 := by
    rw [phase,Nat.cast_one,one_mul,← AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=m))]
    exact mt ZMod.injective_stdAddChar.eq_iff.mp hk
  have hd : 0 < y-x := by omega
  have hh : ((y-x:ℕ):ℝ)*‖phase k 1-1‖ ≤ 1 := by
    apply le_trans _ hs
    gcongr;omega
  have h' := phase_separation (phase_norm ..) hh
  have hh' : phase k (y-x) = 1 := by
    rw [phase,Nat.cast_sub hx,sub_mul,he,sub_self,AddChar.map_zero_eq_one]
  rw [← phase_mul,one_mul,hh',sub_self,norm_zero,mul_zero] at h'
  exact (not_lt_of_ge h') (mul_pos (Nat.cast_pos.mpr hd) (norm_pos_iff.mpr (sub_ne_zero.mpr h)))

lemma bil_sq {A B : Finset ℕ} {S : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) :
    ‖bil A B k‖^2 ≤ (#A:ℝ)*m*#B := by
  let f (v : ℕ) := ((v:ZMod m)*k).val
  have hi : Set.InjOn f B := by
    intro x hx y hy he
    have h : (x:ZMod m)*k = y*k := ZMod.val_injective m he
    rcases le_total x y with h'|h'
    · exact le_antisymm h' (small_inj hk hs h' (hb x hx y hy) h)
    · exact le_antisymm (small_inj hk hs h' (hb y hy x hx) h.symm) h'
  have he : bil A B k = ∑ u ∈ A, wave (B.image f) id (u:ZMod m) := by
    apply sum_congr rfl
    intro u _
    rw [wave,sum_image hi]
    exact sum_congr rfl fun v _ => phase_sym k u v
  have h' : Set.InjOn (Nat.cast : ℕ → ZMod m) A := by
    intro x hx y hy h
    exact ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt
      (mem_range.mp (ha hx)) (mem_range.mp (ha hy))
  rw [he,← sum_image h']
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have hc := sum_mul_sq_le_sq_mul_sq (R := ℝ) (A.image (Nat.cast : ℕ → ZMod m)) 1
    (fun u => ‖wave (B.image f) id u‖)
  simp only [Pi.one_apply,one_mul,one_pow,sum_const,nsmul_eq_mul,card_image_of_injOn h',mul_one] at hc
  apply hc.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _))
  have hf : ∀ j ∈ B.image f, j < m := by
    intro j hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    exact ZMod.val_lt _
  rw [target_energy hf,card_image_of_injOn hi]


lemma geom_large {S : ℕ} {k : ZMod m} (hs : 1 < (S:ℝ)*‖phase k 1-1‖) (D : ℕ) :
    ‖geom D k‖ ≤ 2*S := by
  have he : geom D k * (phase k 1-1) = phase k D - 1 := by
    rw [geom,wave]
    have h (i : ℕ) : phase k (id i) = phase k 1 ^ i := by rw [← phase_mul,one_mul];rfl
    simp_rw [h]
    rw [geom_sum_mul,← phase_mul,one_mul]
  have ht : ‖geom D k‖*‖phase k 1-1‖ ≤ 2 := by
    rw [← norm_mul,he]
    exact (norm_sub_le ..).trans (by simp [phase_norm];norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left hs.le (norm_nonneg (geom D k)),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg S : (0:ℝ) ≤ S)]

lemma point_bound {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3)
    {k : ZMod m} (hk : k ≠ 0) :
    4*(m:ℝ)*‖bil A B k‖*‖geom D k‖^2 ≤ (#A:ℝ)*#B*D^3 := by
  by_cases h : S*‖phase k 1-1‖ ≤ 1
  · have hh : 4*(m:ℝ)*‖bil A B k‖ ≤ (#A:ℝ)*#B*D := by
      have ht : 16*(m:ℝ)^3 ≤ (#A:ℝ)*#B*D^2 := by exact_mod_cast h₁
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left (bil_sq ha hb hk h)
        (show 0 ≤ 16*(m:ℝ)^2 by positivity),mul_le_mul_of_nonneg_right ht
          (show 0 ≤ (#A:ℝ)*#B by positivity)]
    have hg : ‖geom D k‖ ≤ D := by simpa only [geom,card_range] using wave_norm (range D) id k
    convert! mul_le_mul hh (pow_le_pow_left₀ (by positivity) hg 2)
      (by positivity) (by positivity) using 1
    ring
  have hf : ‖bil A B k‖ ≤ (#A:ℝ)*#B := by
    apply (norm_sum_le _ _).trans
    simpa [wave] using sum_le_sum (s := A) (fun u _ => wave_norm B (fun v => u*v) k)
  have ht : 16*(S:ℝ)^2*m ≤ (D:ℝ)^3 := by exact_mod_cast h₂
  calc
    _ ≤ 4*(m:ℝ)*((#A:ℝ)*#B)*(2*S:ℝ)^2 := by
      gcongr
      exact geom_large (not_le.mp h) D
    _ ≤ _ := by
      convert! mul_le_mul_of_nonneg_left ht (show 0 ≤ (#A:ℝ)*#B by positivity) using 1;ring


abbrev Six := (ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ
def allSix (A B : Finset ℕ) (D : ℕ) := (A ×ˢ B) ×ˢ (range D ×ˢ range D ×ˢ range D) ×ˢ range D
def total (c : ℕ) (u : Six) :=
  c+u.1.1*u.1.2+u.2.1.1+u.2.1.2.1+u.2.1.2.2+u.2.2
def hits (A B : Finset ℕ) (D m n c : ℕ) :=
  (allSix A B D).filter fun u => total c u ≡ n [MOD m]
noncomputable def component (A B : Finset ℕ) (D n c : ℕ) (k : ZMod m) :=
  phase k c * bil A B k * geom D k ^ 4 * conj (phase k n)

lemma expansion (A B : Finset ℕ) (D n c : ℕ) (k : ZMod m) :
    component A B D n c k =
      ∑ u ∈ allSix A B D, phase k (total c u)*conj (phase k n) := by
  rw [component,show geom D k^4 = geom D k*geom D k*geom D k*geom D k by ring]
  simp only [allSix,sum_product,total,phase_add,geom,wave,id_eq,bil,← mul_sum,← sum_mul]
  ring

lemma ortho_total (A B : Finset ℕ) (D n c : ℕ) :
    ∑ k : ZMod m, component A B D n c k = (m:ℂ)*#(hits A B D m n c) := by
  simp_rw [expansion]
  rw [sum_comm,hits,← sum_boole,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [ortho_mod]
  split <;> simp

lemma count_hits {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D^4 ≤ 2*m*#(hits A B D m n c) := by
  classical
  let U := (univ : Finset (ZMod m)).erase 0
  let f := component A B D n c (m := m)
  have he : 4*(m:ℝ)*‖∑ k ∈ U, f k‖ ≤ (#A:ℝ)*#B*D^3*(m*D) := by
    calc
      _ ≤ 4*(m:ℝ)*∑ k ∈ U, ‖f k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ k ∈ U, (#A:ℝ)*#B*D^3*‖geom D k‖^2 := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        simp only [f,component,norm_mul,phase_norm,Complex.norm_conj,one_mul,mul_one,norm_pow]
        convert! mul_le_mul_of_nonneg_right (point_bound ha hb h₁ h₂ (mem_erase.mp hk).1)
          (sq_nonneg ‖geom D k‖) using 1
        ring
      _ ≤ ∑ k : ZMod m, (#A:ℝ)*#B*D^3*‖geom D k‖^2 :=
        sum_le_univ_sum_of_nonneg (by intro; positivity)
      _ = _ := by
        rw [← mul_sum]
        simp only [geom]
        rw [target_energy (S := range D) (fun _ h => (mem_range.mp h).trans_le hd),card_range]
  have h0 : f 0 = (↑(#A):ℂ)*#B*D^4 := by
    simp [f,component,phase,bil,geom,wave,AddChar.map_zero_eq_one]
  have hs : f 0 + ∑ k ∈ U, f k = (m:ℂ)*#(hits A B D m n c) := by
    unfold U
    rw [add_sum_erase _ _ (mem_univ _)]
    exact ortho_total A B D n c
  rw [h0] at hs
  have hh := Complex.abs_re_le_norm (∑ k ∈ U, f k)
  have hr := congrArg Complex.re hs
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,
    zero_mul,mul_zero,sub_zero,add_zero,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im] at hr
  have hm := NeZero.pos m
  have he' : 4*‖∑ k ∈ U, f k‖ ≤ (#A:ℝ)*#B*D^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    nlinarith only [he]
  suffices (#A:ℝ)*#B*D^4 ≤ 2*(m:ℝ)*#(hits A B D m n c) by exact_mod_cast this
  linarith [neg_le_abs (∑ k ∈ U, f k).re,norm_nonneg (∑ k ∈ U, f k)]


def found (A B : Finset ℕ) (D m n c : ℕ) :=
  (hits A B D m n c).image Prod.fst

omit [NeZero m] in
lemma hit_cost {D : ℕ} (hd : D ≤ m) (A B : Finset ℕ) (n c : ℕ) :
    #(hits A B D m n c) ≤ #(found A B D m n c)*D^3 := by
  let S := found A B D m n c ×ˢ (range D ×ˢ range D ×ˢ range D)
  have he : #S = #(found A B D m n c)*D^3 := by simp only [S,card_product,card_range]; ring
  rw [← he]
  refine card_le_card_of_injOn (fun u : Six => (u.1,u.2.1)) ?_ ?_
  · intro u hu
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,
      (mem_product.mp (mem_product.mp (mem_filter.mp hu).1).2).1⟩
  · rintro ⟨p,t,i⟩ hi ⟨q,r,j⟩ hj he
    change (p,t) = (q,r) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    simp only [mem_coe,hits,allSix,mem_filter,mem_product,mem_range] at hi hj
    have h := Nat.ModEq.add_left_cancel' (c+p.1*p.2+t.1+t.2.1+t.2.2) (a := i) (b := j) he
    rw [h.eq_of_lt_of_lt (hi.1.2.2.trans_le hd) (hj.1.2.2.trans_le hd)]

theorem many_pairs {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m) (hp : 0 < D)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D ≤ 2*m*#(found A B D m n c) := by
  have h := (count_hits ha hb hd h₁ h₂ n c).trans (Nat.mul_le_mul_left _ (hit_cost hd ..))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < D^3)
  convert! h using 1 <;> ring

omit [NeZero m] in
lemma found_mem {A B : Finset ℕ} {u v D n c : ℕ} (h : (u,v) ∈ found A B D m n c) :
    u ∈ A ∧ v ∈ B ∧ ∃ r ≤ 4*D, c+u*v+r ≡ n [MOD m] := by
  obtain ⟨⟨⟨u',v'⟩,⟨i,j,k⟩,l⟩,hh,he⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u',v') = (u,v) from he)
  replace hh := mem_filter.mp hh
  simp only [allSix,mem_product,mem_range,total] at hh
  exact ⟨hh.1.1.1,hh.1.1.2,i+j+k+l,by omega,by simpa only [add_assoc] using hh.2⟩

end Bilinear
namespace Short
open Products Frequencies Averages Variance Residues Periods Blocks Bilinear

def U (p : ℕ) := p*(p-1)
def fat (t : ℕ) (A : Finset ℕ) := (A ×ˢ range (t^42)).image fun v => U v.1 + v.2

lemma save {c t i j : ℕ} (ht : 10^10 ≤ t) (hc : c ≤ 10^10) (h : i < j) :
    c*t^i ≤ t^j := by
  calc
    _ ≤ t*t^i := Nat.mul_le_mul_right _ (hc.trans ht)
    _ = t^(i+1) := (pow_succ' ..).symm
    _ ≤ t^j := Nat.pow_le_pow_right (by omega) h

lemma U_eq {p : ℕ} (h : 0 < p) : U p+p=p^2 := by
  rw [U,← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel h,sq]

lemma U_le (p : ℕ) : U p ≤ p^2 := by rw [U,sq];exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

lemma U_mono : Monotone U := fun _ _ h => Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

lemma U_gap {x y w : ℕ} (h : x < y) (hw : w ≤ x) : U x+w ≤ U y := by
  have hh := U_mono (show x+1 ≤ y from h)
  rw [U,Nat.add_sub_cancel] at hh
  nlinarith only [hh,U_le x,hw]

lemma U_diff {a p t : ℕ} (ha : a ≤ p) (hp : p ≤ 4*t^78) (hg : p ≤ a+t^62) :
    U p ≤ U a+8*t^140 := by
  have h₁ : p^2-a^2 ≤ 8*t^140 := by
    have he : p^2-a^2 = (p-a)*(p+a) := (Nat.sq_sub_sq p a).trans (mul_comm ..)
    rw [he]
    exact (Nat.mul_le_mul (show p-a ≤ t^62 by omega)
      (show p+a ≤ 8*t^78 by omega)).trans (le_of_eq (by ring))
  have h₂ : a^2 ≤ U a+a := by
    rcases a.eq_zero_or_pos with rfl|h
    · simp
    · rw [U_eq h]
  rcases p.eq_zero_or_pos with rfl|h
  · simp [U]
  have := U_eq h
  omega

structure Block (t a : ℕ) (P : Finset ℕ) : Prop where
  many : t^61 ≤ #P
  valid : ∀ p ∈ P, t^78 ≤ p ∧ p ≤ 4*t^78 ∧ a ≤ p ∧ p ≤ a+t^62

lemma fat_card {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    #(fat t P) = #P*t^42 := by
  have hh : t^42 ≤ t^78 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [fat,card_image_of_injOn,card_product,card_range]
  rintro ⟨p,i⟩ h ⟨q,j⟩ h' he
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨h₃,h₄⟩ := mem_product.mp h'
  have hi : i < t^42 := mem_range.mp h₂
  have hj : j < t^42 := mem_range.mp h₄
  change U p+i = U q+j at he
  rcases lt_trichotomy p q with h|h|h
  · have := U_gap h (hh.trans (hp.valid p h₁).1);omega
  · subst q;exact Prod.ext rfl (Nat.add_left_cancel he)
  · have := U_gap h (hh.trans (hp.valid q h₃).1);omega

lemma fat_mem {t a x : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t)
    (hx : x ∈ fat t P) :
    x ≤ 17*t^156 ∧ U a ≤ x ∧ x ≤ U a+9*t^140 := by
  obtain ⟨⟨p,i⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨_,h₃,h₄,h₅⟩ := hp.valid p h₁
  have hh : i < t^42 := mem_range.mp h₂
  have hu := U_diff h₄ h₃ h₅
  have hh' : U p ≤ 16*t^156 :=
    (U_le p).trans ((Nat.pow_le_pow_left h₃ 2).trans (le_of_eq (by ring)))
  have := U_mono h₄
  have h6 : t^42 ≤ t^140 := Nat.pow_le_pow_right (by omega) (by decide)
  have h7 : t^42 ≤ t^156 := Nat.pow_le_pow_right (by omega) (by decide)
  change U p+i ≤ _ ∧ _ ≤ U p+i ∧ U p+i ≤ _
  omega


lemma choose_modulus {t n a b : ℕ} (ht : 10^10 ≤ t) (hl : t^400 ≤ n)
    (hu : n ≤ 2*t^400) (ha : U a ≤ 17*t^156) (hb : U b ≤ 17*t^156) :
    ∃ m : ℕ, t^200 ≤ m ∧ m ≤ 4*t^200 ∧
      tri m+U a*U b ≤ n ∧ n ≤ tri m+U a*U b+m := by
  have hp := save (c := 579) (i := 312) (j := 400) ht (by decide) (by decide)
  have hp' := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 200 ≤ 312)
  have h₁ : tri (t^200)+U a*U b ≤ n := by
    nlinarith only [tri_twice (t^200),Nat.mul_le_mul ha hb,hp,hp',hl]
  have h₂ : n ≤ tri (4*t^200) := by
    nlinarith only [tri_twice (4*t^200),hu,Nat.zero_le (t^400),Nat.zero_le (t^200)]
  obtain ⟨m,hm,h₃,h₄⟩ := floor_aux tri (by decide) (fun i => by rw [tri_succ];omega)
    (n-U a*U b) (4*t^200) (by omega)
  have h₅ : t^200 ≤ m := by
    by_contra! h
    have hh : tri (m+1) ≤ tri (t^200) := by
      have he := Nat.mul_le_mul (show m+1 ≤ t^200 from h) (Nat.add_le_add_right h 1)
      exact Nat.div_le_div_right he
    omega
  rw [tri_succ] at h₄
  exact ⟨m,h₅,hm,by omega,by omega⟩

lemma loss_product {x y a b L R : ℕ} (ha : a ≤ x) (_hb : b ≤ y)
    (hx : x ≤ a+R) (hy : y ≤ b+R) (hxl : x ≤ L) (hyl : y ≤ L) :
    x*y ≤ a*b+2*L*R := by
  have h := Nat.mul_le_mul_right y hx
  have h' := Nat.mul_le_mul_left a hy
  nlinarith only [h,h',Nat.mul_le_mul_right R hyl,Nat.mul_le_mul_right R (ha.trans hxl)]

lemma lower_shift {t m n B V W s : ℕ} (ht : 10^10 ≤ t)
    (hm : t^200 ≤ m) (h₁ : tri m+B ≤ n) (h₂ : n ≤ tri m+B+m)
    (hB : B ≤ V) (hv : V ≤ B+306*t^296)
    (hw : W ≤ V) (hv' : V ≤ W+34*t^198) (hs : s ≤ 4*t^198)
    (he : tri m+t^198+V+s ≡ n [MOD m]) :
    ∃ z, 0 < z ∧ W+tri z ≤ n ∧ n ≤ W+tri z+39*t^198 := by
  have ht' : 0 < t := by omega
  have hd : 0 < t^198 := by positivity
  have hm' : 0 < m := (by positivity : 0 < t^200).trans_le hm
  have hh : n ≤ tri m+t^198+V+s := by
    by_contra! h
    have hi := (Nat.modEq_iff_dvd' h.le).mp he
    have := Nat.le_of_dvd (by omega : 0 < n-(tri m+t^198+V+s)) hi
    omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hh).mp he.symm
  have hD : t^198 ≤ t^296 := Nat.pow_le_pow_right ht' (by decide)
  have hj' : m*j ≤ 311*t^296 := by omega
  have hj₁ : j ≤ 311*t^96 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^200)
    exact ((Nat.mul_le_mul_right j hm).trans hj').trans (le_of_eq (by ring))
  have hj₂ := hj₁.trans (save ht (by decide) (by decide : 96 < 98))
  have hsmall : j < m := by
    have hh := Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 98 < 200)
    omega
  have hsq : j^2 ≤ t^198 := by
    have h := Nat.pow_le_pow_left hj₂ 2
    rw [← pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right ht' (by decide))
  let z := m-j
  have hz : z+j=m := Nat.sub_add_cancel hsmall.le
  have htj : 2*tri z+2*(m*j)+j=2*tri m+j^2 := by
    nlinarith only [tri_twice z,tri_twice m,hz,congrArg (fun i => i^2) hz,
      congrArg (·*j) hz]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) j
  exact ⟨z,by omega,by omega,by omega⟩


def Good (t n : ℕ) (u : ℕ × ℕ) :=
  ∃ z, 0 < z ∧ U u.1*U u.2+tri z ≤ n ∧ n ≤ U u.1*U u.2+tri z+39*t^198

noncomputable def ways (t n : ℕ) (P Q : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (P ×ˢ Q).filter (Good t n)

lemma ways_mem {t n : ℕ} {P Q : Finset ℕ} {u : ℕ × ℕ} :
    u ∈ ways t n P Q ↔ (u.1 ∈ P ∧ u.2 ∈ Q) ∧ Good t n u := by
  classical
  simp [ways]

lemma thick_hits {t n m a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hm : t^200 ≤ m)
    (h₁ : tri m+U a*U b ≤ n) (h₂ : n ≤ tri m+U a*U b+m) :
    #(found (fat t P) (fat t Q) (t^198) m n (tri m+t^198)) ≤ #(ways t n P Q)*(t^42)^2 := by
  let S := ways t n P Q ×ˢ (range (t^42) ×ˢ range (t^42))
  have he : #S = #(ways t n P Q)*(t^42)^2 := by simp only [S,card_product,card_range,sq (t^42)]
  rw [← he]
  apply card_le_card_of_surjOn (fun v : (ℕ × ℕ) × ℕ × ℕ =>
    (U v.1.1+v.2.1,U v.1.2+v.2.2))
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,s,hs,hm'⟩ := found_mem h
  obtain ⟨hx',ha,hx₂⟩ := fat_mem hp ht hx
  obtain ⟨hy',hb,hy₂⟩ := fat_mem hq ht hy
  have hv := loss_product ha hb hx₂ hy₂ hx' hy'
  rw [show 2*(17*t^156)*(9*t^140) = 306*t^296 by ring] at hv
  obtain ⟨⟨p,i⟩,hpi,he₁⟩ := mem_image.mp hx
  obtain ⟨⟨q,j⟩,hqj,he₂⟩ := mem_image.mp hy
  change U p+i = x at he₁
  change U q+j = y at he₂
  obtain ⟨hp',hi⟩ := mem_product.mp hpi
  obtain ⟨hq',hj⟩ := mem_product.mp hqj
  have hi' : i < t^42 := mem_range.mp hi
  have hj' : j < t^42 := mem_range.mp hj
  have hw := loss_product (a := U p) (b := U q) (R := t^42)
    (by omega) (by omega) (by omega) (by omega) hx' hy'
  rw [show 2*(17*t^156)*t^42 = 34*t^198 by ring] at hw
  have hh := lower_shift ht hm h₁ h₂ (Nat.mul_le_mul ha hb) hv
    (Nat.mul_le_mul (by omega : U p ≤ x) (by omega : U q ≤ y)) hw hs hm'
  refine ⟨((p,q),i,j),mem_product.mpr ⟨ways_mem.mpr ⟨⟨hp',hq'⟩,hh⟩,
    mem_product.mpr ⟨hi,hj⟩⟩,Prod.ext he₁ he₂⟩


lemma fat_many {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    t^103 ≤ #(fat t P) := by
  rw [fat_card hp ht, show t^103 = t^61*t^42 by ring]
  exact Nat.mul_le_mul_right _ hp.many

lemma base_small {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    U a ≤ 17*t^156 := by
  obtain ⟨p,hp'⟩ := card_pos.mp ((by positivity : 0 < t^103).trans_le (fat_many hp ht))
  obtain ⟨h₁,h₂,_⟩ := fat_mem hp ht hp'
  exact h₂.trans h₁

lemma block_estimate {t n a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hl : t^400 ≤ n) (hu : n ≤ 2*t^400) :
    #P * #Q ≤ 8*t^2*#(ways t n P Q) := by
  obtain ⟨m,hm,hm',hm₁,hm₂⟩ := choose_modulus ht hl hu (base_small hp ht) (base_small hq ht)
  have ht' : 0 < t := by omega
  have : NeZero m := ⟨((by positivity : 0 < t^200).trans_le hm).ne'⟩
  have ha : fat t P ⊆ range m := by
    intro x hx
    have := (fat_mem hp ht hx).1
    have := save (c := 18) ht (by decide) (by decide : 156 < 200)
    have : 0 < t^156 := by positivity
    exact mem_range.mpr (by omega)
  have hb : ∀ x ∈ fat t Q, ∀ y ∈ fat t Q, y ≤ x+9*t^140 := by
    intro x hx y hy
    have := (fat_mem hq ht hx).2.1
    have := (fat_mem hq ht hy).2.2
    omega
  have h₁ : 16*m^3 ≤ #(fat t P)*#(fat t Q)*(t^198)^2 := by
    calc
      _ ≤ 16*(4*t^200)^3 := by gcongr
      _ = 1024*t^600 := by ring
      _ ≤ t^602 := save ht (by decide) (by decide)
      _ = t^103*t^103*(t^198)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (fat_many hp ht) (fat_many hq ht))
  have h₂ : 16*(9*t^140)^2*m ≤ (t^198)^3 := by
    calc
      _ ≤ 16*(9*t^140)^2*(4*t^200) := Nat.mul_le_mul_left _ hm'
      _ = 5184*t^480 := by ring
      _ ≤ t^594 := save ht (by decide) (by decide)
      _ = _ := by ring
  have h := many_pairs ha hb ((Nat.pow_le_pow_right ht' (by decide : 198 ≤ 200)).trans hm)
    (by positivity) h₁ h₂ n (tri m+t^198)
  have h' := h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm') (thick_hits hp hq ht hm hm₁ hm₂))
  rw [fat_card hp ht, fat_card hq ht] at h'
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (t^42)^2*t^198)
  convert! h' using 1 <;> ring

end Short
namespace Clusters
open Products Frequencies Averages Variance Residues Periods Blocks Bilinear Short Filter Topology

def band (x : ℕ) := (2*x).primesLE \ x.primesLE

lemma band_mem {x p : ℕ} : p ∈ band x ↔ x < p ∧ p ≤ 2*x ∧ p.Prime := by
  rw [band,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  grind

lemma weighted_band (x : ℕ) :
    Chebyshev.theta (↑(2*x:ℕ)) - Chebyshev.theta x ≤ (#(band x):ℝ)*Real.log ↑(2*x:ℕ) := by
  have hs : x.primesLE ⊆ (2*x).primesLE := by
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,hp'⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,
    Nat.floor_natCast,Nat.floor_natCast,← sum_sdiff_eq_sub hs,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hp,hp'⟩ := band_mem.mp hp
  exact Real.log_le_log (by exact_mod_cast hp'.pos) (by exact_mod_cast hp)

lemma many_band : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 2*#(band x)*Real.log ↑(2*x:ℕ) := by
  have hh := OMAPNT.tendsto_theta_div.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun x : ℕ => 2*x) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i;omega) tendsto_id
  filter_upwards [(hh.comp hg).eventually (lt_mem_nhds (show (7:ℝ)/8 < 1 by norm_num)),
    hh.eventually (gt_mem_nhds (show (1:ℝ) < 5/4 by norm_num)),eventually_gt_atTop 0]
    with x h₁ h₂ hx
  simp only [Function.comp_apply] at h₁ h₂
  have h₃ := (lt_div_iff₀ (by positivity)).mp h₁
  have h₄ := (div_lt_iff₀ (by positivity)).mp h₂
  have h₅ := weighted_band x
  push_cast at h₃ h₅ ⊢
  linarith

lemma bands_large : ∀ᶠ t : ℕ in atTop, ∀ x, t^78 ≤ x → x ≤ 2*t^78 →
    6*t^77 ≤ #(band x) := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 many_band
  have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num)),
    eventually_ge_atTop X,eventually_ge_atTop 4] with t ht htx ht₄
  intro x hx hx'
  have htt := Nat.le_self_pow (by decide : 78 ≠ 0) t
  have h := hX x (by omega)
  have h₁ : (0:ℝ) < t := by positivity
  simp only [Function.comp_apply,pow_one,one_mul,add_zero] at ht
  have h' := (div_lt_div_iff₀ h₁ (by norm_num)).mp ht
  have hl : Real.log ↑(2*x:ℕ) ≤ 79*Real.log t := by
    have hx₁ : 0 < 2*x := by omega
    have hg : 2*x ≤ t^79 := by
      rw [show t^79 = t*t^78 by ring];nlinarith
    have hb := Real.log_le_log (Nat.cast_pos.mpr hx₁ : (0:ℝ) < ↑(2*x:ℕ))
      (by exact_mod_cast hg : ((2*x:ℕ):ℝ) ≤ (t:ℝ)^79)
    simpa [Real.log_pow] using hb
  have h₂ : (t:ℝ)^78 ≤ 2*#(band x)*(t/12:ℝ) :=
    (le_trans (by exact_mod_cast hx) h).trans
      (mul_le_mul_of_nonneg_left (hl.trans (by linarith)) (by positivity))
  have h₃ : 6*(t:ℝ)^77 ≤ #(band x) := by
    apply le_of_mul_le_mul_right _ h₁
    nlinarith only [h₂]
  exact_mod_cast h₃


def index (t p : ℕ) := p/t^62
def group (t : ℕ) (P : Finset ℕ) (i : ℕ) := P.filter fun p => index t p = i
def buckets (t : ℕ) := range (4*t^16+1)
def dense (t : ℕ) (P : Finset ℕ) :=
  (buckets t).filter fun i => t^61 ≤ #(group t P i)

lemma group_block {t x i : ℕ} (ht : 10^10 ≤ t) (hx : t^78 ≤ x) (hx' : x ≤ 2*t^78)
    (hi : i ∈ dense t (band x)) :
    Block t (i*t^62) (group t (band x) i) := by
  refine ⟨(mem_filter.mp hi).2,fun p hp => ?_⟩
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hp,hp',_⟩ := band_mem.mp hp
  change p/t^62 = i at he
  have hh := Nat.div_add_mod p (t^62)
  have hh' := Nat.mod_lt p (show 0 < t^62 by positivity)
  have := Nat.zero_le (p%(t^62))
  rw [mul_comm (t^62),he] at hh
  omega

lemma retained {t x : ℕ} (ht : 10^10 ≤ t) (hx : x ≤ 2*t^78)
    (h : 6*t^77 ≤ #(band x)) :
    t^77 ≤ ∑ i ∈ dense t (band x), #(group t (band x) i) := by
  let P := band x
  let f := fun i => #(group t P i)
  have ht' : 0 < t := by omega
  have he : ∑ i ∈ buckets t, f i = #P := by
    rw [show ∑ i ∈ buckets t, f i = #{p ∈ P | index t p ∈ buckets t} from
      sum_card_fiberwise_eq_card_filter ..]
    congr 1
    apply filter_true_of_mem
    intro p hp
    apply mem_range.mpr
    rw [index,Nat.div_lt_iff_lt_mul (by positivity)]
    have hu := (band_mem.mp hp).2.1
    rw [add_mul,one_mul,show 4*t^16*t^62 = 4*t^78 by ring]
    have : 0 < t^62 := by positivity
    omega
  let I := (buckets t).filter fun i => ¬t^61 ≤ f i
  have hl : ∑ i ∈ I, f i ≤ 5*t^77 := by
    calc
      _ ≤ ∑ _ ∈ I, t^61 := sum_le_sum fun _ hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      _ = #I*t^61 := by simp
      _ ≤ #(buckets t)*t^61 := Nat.mul_le_mul_right _ (card_filter_le ..)
      _ = 4*t^77 + t^61 := by rw [buckets,card_range];ring
      _ ≤ _ := by have := Nat.pow_le_pow_right ht' (by decide : 61 ≤ 77)
                  omega
  rw [← sum_filter_add_sum_filter_not (buckets t) (fun i => t^61 ≤ f i)] at he
  change ∑ i ∈ dense t P, f i + ∑ i ∈ I, f i = #(band x) at he
  change t^77 ≤ ∑ i ∈ dense t P, f i
  omega

lemma sum_pairs (t n : ℕ) (P Q : Finset ℕ) :
    (∑ i ∈ dense t P, ∑ j ∈ dense t Q, #(ways t n (group t P i) (group t Q j))) ≤
      #(ways t n P Q) := by
  classical
  have he (i j : ℕ) :
      ways t n (group t P i) (group t Q j) =
       (ways t n P Q).filter fun u => (index t u.1,index t u.2) = (i,j) := by
    ext u
    rw [ways_mem,mem_filter,ways_mem,group,group,mem_filter,mem_filter,Prod.mk.injEq]
    tauto
  simp_rw [he]
  rw [← sum_product (f := fun ij : ℕ × ℕ =>
    #{u ∈ ways t n P Q | (index t u.1,index t u.2) = ij}),sum_card_fiberwise_eq_card_filter]
  exact card_filter_le ..


def lower (t : ℕ) := band (t^78)
def higher (t : ℕ) := band (2*t^78)
noncomputable def near (t n : ℕ) := ways t n (lower t) (higher t)

theorem count_near :
    ∀ᶠ t : ℕ in atTop, ∀ n, t^400 ≤ n → n ≤ 2*t^400 →
      t^154 ≤ 8*t^2*#(near t n) := by
  filter_upwards [bands_large,eventually_ge_atTop (10^10)] with t ht ht'
  intro n hl hu
  have h₁ := retained ht' (show t^78 ≤ 2*t^78 by omega) (ht _ le_rfl (by omega))
  have h₂ := retained ht' (show 2*t^78 ≤ 2*t^78 by omega) (ht _ (by omega) le_rfl)
  rw [show t^154=t^77*t^77 by ring]
  apply (Nat.mul_le_mul h₁ h₂).trans
  rw [sum_mul_sum]
  apply le_trans _ (Nat.mul_le_mul_left (8*t^2) (sum_pairs t n (lower t) (higher t)))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  exact block_estimate (group_block ht' le_rfl (by omega) hi)
    (group_block ht' (by omega) le_rfl hj) ht' hl hu

lemma band_pair {t n : ℕ} {u : ℕ × ℕ} (h : u ∈ near t n) :
    u.1.Prime ∧ u.2.Prime ∧ u.1 ≤ 2*t^78 ∧ 2*t^78 < u.2 := by
  obtain ⟨hp,hq⟩ := (ways_mem.mp h).1
  exact ⟨(band_mem.mp hp).2.2,(band_mem.mp hq).2.2,(band_mem.mp hp).2.1,(band_mem.mp hq).1⟩

def semi (u : ℕ × ℕ) := u.1*u.2

lemma semi_inj (t n : ℕ) : Set.InjOn semi (near t n) := by
  rintro ⟨p,q⟩ hu ⟨r,s⟩ hv he
  obtain ⟨hp,_,hp',_⟩ := band_pair hu
  obtain ⟨hr,_,_,hs⟩ := band_pair hv
  change p*q=r*s at he
  change p ≤ 2*t^78 at hp'
  change 2*t^78 < s at hs
  have hd : p ∣ r*s := ⟨q,he.symm⟩
  have hn : ¬p ∣ s := fun h => (show p ≠ s by omega)
    ((Nat.prime_dvd_prime_iff_eq hp (band_pair hv).2.1).mp h)
  have he' : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp ((hp.dvd_mul.mp hd).resolve_right hn)
  subst r
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he)

lemma semi_weight {t n : ℕ} {u : ℕ × ℕ} (h : u ∈ near t n) :
    ((semi u)^2).totient = U u.1*U u.2 := by
  obtain ⟨hp,hq,hl,hr⟩ := band_pair h
  have hc := (Nat.coprime_primes hp hq).mpr (hl.trans_lt hr).ne
  rw [semi,square_weight _ (Nat.mul_pos hp.pos hq.pos),Nat.totient_mul hc,
    Nat.totient_prime hp,Nat.totient_prime hq,U,U]
  ring


lemma round_four {t r : ℕ} (ht : 10^10 ≤ t) (hr : r ≤ 39*t^198) :
    ∃ x e, x^4+e=r ∧ e<t^149 := by
  obtain ⟨x,_,hx,hx'⟩ := floor_aux (·^4) (by decide)
    (fun i => Nat.pow_lt_pow_left (Nat.lt_succ_self i) (by decide)) r r
    (Nat.le_self_pow (by decide) _)
  have ht' : 1 < t := by omega
  have h₁ : 16*x^3 ≤ t^149 := by
    have h₂ : (16*x^3)^4 ≤ (t^149)^4 := by
      calc
        _ = 16^4*(x^4)^3 := by ring
        _ ≤ 16^4*(39*t^198)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hx.trans hr) _)
        _ = (16^4*39^3)*t^594 := by ring
        _ ≤ t^596 := save ht (by decide) (by decide)
        _ = _ := by ring
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).not_ge h₂
  refine ⟨x,r-x^4,Nat.add_sub_of_le hx,?_⟩
  by_cases hz : x = 0
  · subst x
    norm_num at hx' ⊢
    have : 0 < t^149 := by positivity
    omega
  have ha : 1 ≤ x := by omega
  have hb := Nat.le_self_pow (by decide : 3 ≠ 0) x
  have hc := Nat.pow_le_pow_right ha (by decide : 2 ≤ 3)
  have he : (x+1)^4 ≤ x^4+16*x^3 := by nlinarith
  omega

lemma near_witness {t n : ℕ} (ht : 10^10 ≤ t) (u : ℕ × ℕ) (hu : u ∈ near t n) :
    ∃ x z e, 0 < z ∧ e < t^149 ∧ x^4+((semi u)^2).totient+tri z+e = n := by
  obtain ⟨z,hz,hl,hr⟩ := (ways_mem.mp hu).2
  obtain ⟨x,e,he,he'⟩ := round_four (r := n-(U u.1*U u.2+tri z)) ht (by omega)
  exact ⟨x,z,e,hz,he',by rw [semi_weight hu];omega⟩

theorem improved_gap : ∀ᶠ t : ℕ in atTop, ∀ n, t^400 ≤ n → n ≤ 2*t^400 →
    ∃ N ≤ n, n < N+t^149 ∧ 2*t^2 < a N := by
  classical
  filter_upwards [count_near,eventually_ge_atTop (10^10)] with t hc ht
  intro n h₁ h₂
  have hn := hc n h₁ h₂
  have hp : t^149*(2*t^2) < #(near t n) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 8*t^2)
    apply lt_of_lt_of_le _ hn
    rw [show 8*t^2*(t^149*(2*t^2)) = 16*t^153 by ring,show t^154 = t*t^153 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  choose! x z e he using near_witness (n := n) ht
  obtain ⟨i,hi,hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := near t n) (t := range (t^149)) (f := e) (n := 2*t^2)
    (fun u hu => mem_range.mpr (he u hu).2.1) (by simpa using hp)
  have hi' := mem_range.mp hi
  refine ⟨n-i,by omega,by omega,lt_of_lt_of_le hcard ?_⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun u => (x u,semi u,z u)) ?_ ?_ (reps_finite (n-i))
  · intro u hu
    obtain ⟨hm,hi''⟩ := mem_filter.mp hu
    obtain ⟨hz,_,heq⟩ := he u hm
    obtain ⟨p,q,_⟩ := band_pair hm
    exact ⟨Nat.mul_pos p.pos q.pos,hz,
      show x u^4 + ((semi u)^2).totient + tri (z u) = n-i by omega⟩
  · exact fun u hu v hv h => semi_inj t n (mem_filter.mp hu).1 (mem_filter.mp hv).1
      (congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) h)


lemma elementary_growth (t j : ℕ) : (t+1)^(j+1) ≤ (t+1)*t^j + j*(t+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := Nat.mul_le_mul_left t ih
    rw [pow_succ _ (j+1),pow_succ t j]
    calc
      _ = t*(t+1)^(j+1)+(t+1)^(j+1) := by ring
      _ ≤ t*((t+1)*t^j+j*(t+1)^j)+(t+1)^(j+1) := Nat.add_le_add_right he _
      _ ≤ _ := by rw [pow_succ]; nlinarith [Nat.zero_le (j*(t+1)^j)]

lemma growth {t j : ℕ} (ht : 2*j ≤ t) : (t+1)^j ≤ 2*t^j := by
  have h := elementary_growth t j
  rw [pow_succ (t+1) j] at h
  have h' := Nat.mul_le_mul_right ((t+1)^j) (show 2*j ≤ t+1 by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t+1)
  nlinarith only [h,h']

theorem uniform_gap :
    ∀ᶠ n : ℕ in atTop, ∃ N ≤ n, (n-N)^400 < n^149 ∧ n < (a N)^200 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp improved_gap
  filter_upwards [eventually_ge_atTop ((T+800)^400)] with n hn
  obtain ⟨t,_,hl,hu⟩ := floor_aux (·^400) (by decide)
    (fun i => Nat.pow_lt_pow_left (Nat.lt_succ_self i) (by decide)) n n
    (Nat.le_self_pow (by decide) _)
  have ht : T+800 ≤ t := by
    by_contra! h
    exact hu.not_ge ((Nat.pow_le_pow_left (show t+1 ≤ T+800 from h) _).trans hn)
  obtain ⟨N,hN,hg,ha⟩ := hT t (by omega) n hl (hu.le.trans (growth (by omega)))
  refine ⟨N,hN,?_,?_⟩
  · have hh := Nat.pow_lt_pow_left (by omega : n-N < t^149) (by decide : 400 ≠ 0)
    exact hh.trans_le ((le_of_eq (show (t^149)^400 = (t^400)^149 by
      rw [← pow_mul,← pow_mul,mul_comm])).trans (Nat.pow_le_pow_left hl _))
  · have hlt : n < (t+1)^400 := hu
    have h' : 2*t^2+1 ≤ a N := ha
    exact hlt.trans_le (by
      rw [show (t+1)^400 = ((t+1)^2)^200 by rw [← pow_mul]]
      apply Nat.pow_le_pow_left
      nlinarith only [h',show 2 ≤ t by omega])

end Clusters
namespace Exact
open Certificate

lemma factor_prod (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ≤ 2*(∏ p ∈ s, (p-1))^2 := by
  have h (t : Finset ℕ) (ht : t ⊆ s) (h2 : 2 ∉ t) :
      (∏ p ∈ t, p) ≤ (∏ p ∈ t, (p-1))^2 := by
    rw [← prod_pow]
    refine prod_le_prod' fun i hi => ?_
    have hi' := (hp i (ht hi)).two_le
    have hi'' : i ≠ 2 := fun he => h2 (he ▸ hi)
    have hu : 2 ≤ i-1 := by omega
    nlinarith [show i-1+1=i by omega]
  by_cases ht : 2 ∈ s
  · have h' := h _ (erase_subset 2 s) (by simp)
    rw [← mul_prod_erase s (fun p => p) ht, ← mul_prod_erase s (fun p => p-1) ht]
    simpa using Nat.mul_le_mul_left 2 h'
  · exact (h _ (Subset.refl _) ht).trans (by omega)

lemma totient_bound {y : ℕ} (hy : 0 < y) : y ≤ 2*y.totient^2 := by
  let P := ∏ p ∈ y.primeFactors, p
  let Q := ∏ p ∈ y.primeFactors, (p-1)
  have hp : 0 < P := prod_pos fun p h => (Nat.mem_primeFactors.mp h).1.pos
  have hf : P ≤ 2*Q^2 := factor_prod _ (fun _ h => (Nat.mem_primeFactors.mp h).1)
  have hP : P ≤ y := Nat.le_of_dvd hy y.prod_primeFactors_dvd
  have he : y.totient*P = y*Q := Nat.totient_mul_prod_primeFactors _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < P^2)
  calc
    _ = y*P*P := by ring
    _ ≤ y*y*(2*Q^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) hf
    _ = 2*(y*Q)^2 := by ring
    _ = _ := by rw [← he];ring

lemma bounds {n x y z : ℕ} (hn : n ≤ 90285) (h : (x,y,z) ∈ reps n) :
    x < 18 ∧ y ≤ 3000 ∧ z ≤ 512 := by
  obtain ⟨hy,_,h⟩ := h
  change 0 < y at hy
  change x^4+(y^2).totient+tri z = n at h
  rw [square_weight y hy] at h
  have hw : y*y.totient ≤ 90285 := by omega
  have hh : y^3 ≤ 2*90285^2 := by
    nlinarith only [Nat.pow_le_pow_left hw 2,Nat.mul_le_mul_left (y^2) (totient_bound hy)]
  refine ⟨?_,?_,?_⟩
  · by_contra! h'
    have := Nat.pow_le_pow_left h' 4;omega
  · by_contra! h'
    have := Nat.pow_le_pow_left (show 3001 ≤ y from h') 3;omega
  · by_contra! h'
    nlinarith [tri_twice z,show tri z ≤ 90285 by omega]

lemma tris_complete {i k z : ℕ} (hi : i ≤ z) (hu : z < i+2^k) :
    (tris i k).testBit (tri z-tri i) = true := by
  induction k generalizing i with
  | zero =>
    have : z=i := by norm_num at hu;omega
    simp [this,tris]
  | succ k ih =>
    rw [tris,Nat.testBit_or,Bool.or_eq_true]
    rw [pow_succ] at hu
    by_cases hl : z < i+2^k
    · exact Or.inl (ih hi hl)
    right
    have hm : Monotone tri := fun _ _ h => Nat.div_le_div_right
      (Nat.mul_le_mul h (Nat.add_le_add_right h 1))
    have h₁ := hm (show i+2^k ≤ z by omega)
    have h₂ := hm (show i ≤ i+2^k by omega)
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,
      show tri z-tri i-(tri (i+2^k)-tri i) = tri z-tri (i+2^k) by omega]
    exact ⟨decide_eq_true (by omega),ih (by omega) (by omega)⟩


def tBits := tris 1 9 <<< 1
def xBits := (multi tBits 18).1

lemma tBits_hit {z : ℕ} (hz : 0 < z) (hu : z ≤ 512) :
    tBits.testBit (tri z) = true := by
  have h := tris_complete (k := 9) (i := 1) hz (by omega)
  have := tri_twice z
  rw [tBits,Nat.testBit_shiftLeft,Bool.and_eq_true]
  exact ⟨decide_eq_true (by nlinarith),h⟩

lemma xBits_hit {x z : ℕ} (hx : x < 18) (hz : 0 < z) (hu : z ≤ 512) :
    xBits.testBit (x^4+tri z) = true := by
  suffices ∀ k : ℕ, x < k → (multi tBits k).1.testBit (x^4+tri z) = true from this 18 hx
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro h
    rw [multi_succ,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : x=k
    · subst k
      right
      rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), tBits_hit hz hu⟩
    · exact Or.inl (ih (by omega))

def uniqueXY (n x y : ℕ) : Bool :=
  ((List.range 3000).all (fun i =>
    decide (n < W (i+1)) || !(xBits.testBit (n-W (i+1))) || decide (i+1=y))) &&
  ((List.range 18).all (fun i =>
    decide (n < W y+i^4) || !(tBits.testBit (n-(W y+i^4))) || decide (i=x)))

def excRows := small.filter fun u => decide (u.1 ∈ exceptional)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
lemma onlyCheck : excRows.all (fun v => uniqueXY v.1 v.2.1.1 v.2.1.2.1) = true := by
  decide +kernel

lemma rowsCheck : exceptional = (excRows.map Prod.fst).toFinset := by decide +kernel


lemma sameXY {n x y r s z : ℕ} (hn : n ≤ 90285) (hu : uniqueXY n x y = true)
    (h : (r,s,z) ∈ reps n) : r=x ∧ s=y := by
  obtain ⟨hr,hs,hz⟩ := bounds hn h
  obtain ⟨hs',hz',he⟩ := h
  change 0 < s at hs'
  change 0 < z at hz'
  change r^4+(s^2).totient+tri z=n at he
  rw [← W_eq hs' (by omega)] at he
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hu
  have hc := List.all_eq_true.mp h₁ (s-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hs',show n-W s = r^4+tri z by omega,xBits_hit hr hz' hz] at hc
  have hw : ¬n < W s := by omega
  simp [hw] at hc
  subst y
  have hc' := List.all_eq_true.mp h₂ r (List.mem_range.mpr hr)
  rw [show n-(W s+r^4) = tri z by omega,tBits_hit hz' hz] at hc'
  have hw' : ¬n < W s+r^4 := by omega
  simp [hw'] at hc'
  exact ⟨hc',rfl⟩

set_option maxRecDepth 15000 in
theorem listed_singleton {n : ℕ} (hn : n ∈ exceptional) : a n = 1 := by
  have hmax : n ≤ 90285 := by
    have : ∀ i ∈ exceptional, i ≤ 90285 := by decide +kernel
    exact this _ hn
  rw [rowsCheck,List.mem_toFinset,List.mem_map] at hn
  obtain ⟨⟨i,⟨x,y,z⟩,v⟩,hi,rfl⟩ := hn
  have hvalid := List.all_eq_true.mp table_check _ (List.mem_filter.mp hi).1
  simp only [Bool.and_eq_true] at hvalid
  have hh : (x,y,z) ∈ reps i := valid_mem hvalid.1.1
  have hc := List.all_eq_true.mp onlyCheck (i,(x,y,z),v) hi
  dsimp only at hc
  change (reps i).ncard = 1
  have he : reps i = {(x,y,z)} := by
    ext ⟨r,s,t⟩
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := sameXY hmax hc h
      have h₁ : r^4+(s^2).totient+tri t=i := h.2.2
      have h₂ : r^4+(s^2).totient+tri z=i := hh.2.2
      have hm : StrictMono tri := strictMono_nat_of_lt_succ fun j => by rw [tri_succ];omega
      have := hm.injective (Nat.add_left_cancel (h₁.trans h₂.symm))
      simpa using this
    · intro h
      exact (Set.mem_singleton_iff.mp h).symm ▸ hh
  rw [he,Set.ncard_singleton]

end Exact

theorem unique_in_range {n : ℕ} (hn : 1 < n) (hu : n ≤ 18000000) :
    a n = 1 ↔ n ∈ Certificate.exceptional :=
  ⟨(Certificate.finite_range n hn hu).2, Exact.listed_singleton⟩
namespace Exclusion
open Products Frequencies Averages Filter Topology

lemma avoid {n x y z : ℕ} (hn : n ≡ 8 [MOD 25]) (h : (x,y,z) ∈ reps n) :
    ¬25 ∣ (y^2).totient := by
  intro hh
  have he : x^4 + (y^2).totient + tri z = n := h.2.2
  have h₁ : 8*x^4+(2*z+1)^2+8*(y^2).totient = 8*n+1 := by
    nlinarith only [he,tri_twice z]
  have h₂ : 8*x^4+(2*z+1)^2 ≡ 8*8+1 [MOD 25] := by
    apply Nat.ModEq.add_right_cancel' (8*(y^2).totient)
    rw [h₁]
    exact ((hn.mul_left 8).add_right 1).trans
      (by simpa using ((Nat.modEq_zero_iff_dvd.mpr hh).mul_left 8).symm.add_left (8*8+1))
  have test : ∀ a b : Fin 25, ¬8*a.val^4+b.val^2 ≡ 8*8+1 [MOD 25] := by decide +kernel
  exact test ⟨x%25,Nat.mod_lt _ (by decide)⟩ ⟨(2*z+1)%25,Nat.mod_lt _ (by decide)⟩
    ((((Nat.mod_modEq x 25).pow 4).mul_left 8).add ((Nat.mod_modEq (2*z+1) 25).pow 2) |>.trans h₂)

def goodP (j : ℕ) := (2^j:ℕ).primesLE.filter fun p => p ≡ 1 [MOD 25]

lemma avoid_prod {y j : ℕ} (h : ¬25 ∣ (y^2).totient) :
    (∏ p ∈ goodP j, p).Coprime y := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hp' := (Nat.mem_primesLE.mp hp).2
  apply hp'.coprime_iff_not_dvd.mpr
  intro hd
  apply h
  apply dvd_trans _ (Nat.totient_dvd_of_dvd (hd.trans (dvd_pow_self y (by decide : (2:ℕ) ≠ 0))))
  rw [Nat.totient_prime hp']
  exact (Nat.modEq_iff_dvd' hp'.pos).mp he.symm

lemma band_term :
    ∀ᶠ j : ℕ in atTop, 1/(j:ℝ) ≤ 40*#(goodP j)*((1:ℝ)/2)^j := by
  have h := (eventual_class (m := 25) (b := 0) (by decide)).filter_mono (le_refl _)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually h,
    eventually_gt_atTop 0] with j hj hj'
  change ((2^j:ℕ):ℝ) ≤ 2*↑(Nat.totient 25)*#(goodP j)*Real.log ↑(2^j:ℕ) at hj
  rw [show Nat.totient 25 = 20 by decide +kernel] at hj
  push_cast at hj
  rw [Real.log_pow] at hj
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hj,mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (#(goodP j):ℝ)*j by positivity)]


lemma tail_cost {p J : ℕ} (hp : 0 < p) :
    (∑ j ∈ Icc 1 J, if p ∈ goodP j then ((1:ℝ)/2)^j else 0) ≤ 2/(p:ℝ) := by
  rw [← sum_filter]
  let s := (Icc 1 J).filter fun j => p ∈ goodP j
  rcases eq_empty_or_nonempty s with h|h
  · change ∑ j ∈ s, _ ≤ _
    rw [h,sum_empty];positivity
  let i := s.min' h
  have hi : i ∈ s := min'_mem _ _
  have hu : p ≤ 2^i := (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hi).2).1).1
  have hs : s ⊆ Ico i (J+1) := by
    intro j hj
    exact mem_Ico.mpr ⟨min'_le _ _ hj,Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hj).1).2⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
  apply (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans
  rw [div_pow,one_pow]
  have h' : (p:ℝ) ≤ 2^i := by exact_mod_cast hu
  field_simp
  linarith

lemma upper_cost (J : ℕ) :
    (∑ j ∈ Icc 1 J, (#(goodP j):ℝ)*((1:ℝ)/2)^j) ≤
      2*∑ p ∈ goodP J, 1/(p:ℝ) := by
  have he (j : ℕ) (hj : j ∈ Icc 1 J) :
      (#(goodP j):ℝ)*((1:ℝ)/2)^j = ∑ p ∈ goodP J, if p ∈ goodP j then ((1:ℝ)/2)^j else 0 := by
    have hs : goodP j ⊆ goodP J := by
      intro p hp
      obtain ⟨hp,hc⟩ := mem_filter.mp hp
      obtain ⟨h,pp⟩ := Nat.mem_primesLE.mp hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨h.trans (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hj).2),pp⟩,hc⟩
    have hh : {p ∈ goodP J | p ∈ goodP j} = goodP j := by
      ext p;rw [mem_filter]; exact and_iff_right_of_imp (@hs p)
    rw [← sum_filter,hh,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_div_assoc,mul_one]
  exact tail_cost (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos

lemma inverse_large (X : ℝ) :
    ∃ J : ℕ, X ≤ ∑ p ∈ goodP J, 1/(p:ℝ) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp band_term
  obtain ⟨J,hJ⟩ := exists_nat_gt (Real.exp (80*X+harmonic B))
  have hp := (Real.exp_pos _).trans hJ
  have h := Real.log_le_log (Real.exp_pos _) hJ.le
  rw [Real.log_exp] at h
  have hm := (h.trans (Real.log_le_log hp (by exact_mod_cast Nat.le_succ J))).trans
    (log_add_one_le_harmonic J)
  have hh : (harmonic J:ℝ) ≤ harmonic B+40*∑ j ∈ Icc 1 J, (#(goodP j):ℝ)*((1:ℝ)/2)^j := by
    have harm (n : ℕ) : (harmonic n:ℝ) = ∑ i ∈ Icc 1 n, 1/(i:ℝ) := by
      rw [harmonic_eq_sum_Icc];push_cast;simp [one_div]
    rw [harm J,harm B,← sum_filter_add_sum_filter_not (Icc 1 J) (fun j => j ≤ B),mul_sum]
    apply add_le_add
    · apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      exact fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    · refine le_trans (b := ∑ j ∈ Icc 1 J with ¬j ≤ B, 40*((#(goodP j):ℝ)*((1:ℝ)/2)^j)) ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      apply sum_le_sum
      intro i hi
      rw [← mul_assoc]
      exact hB i (Nat.le_of_not_ge (mem_filter.mp hi).2)
  exact ⟨J,by linarith only [hm,hh,upper_cost J]⟩


lemma ratio_lower (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, 1/(p:ℝ))*(∏ p ∈ P, p : ℕ).totient ≤ (∏ p ∈ P, p : ℕ) := by
  let d := ∏ p ∈ P, p
  have hd : 0 < d := prod_pos fun p h => (hp p h).pos
  have he : d.totient = ∏ p ∈ P, (p-1) := by
    have he := Nat.totient_mul_prod_primeFactors d
    rw [show d.primeFactors=P from Nat.primeFactors_prod hp,mul_comm] at he
    exact Nat.eq_of_mul_eq_mul_left hd he
  have h : (1+∑ p ∈ P, 1/(p:ℝ))*(∏ p ∈ P, ((p-1:ℕ):ℝ)) ≤ ∏ p ∈ P, (p:ℝ) := by
    clear he hd d
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p P hnot ih =>
      have pp := hp p (mem_insert_self ..)
      have hpp : (0:ℝ) < p := Nat.cast_pos.mpr pp.pos
      specialize ih (fun i hi => hp i (mem_insert_of_mem hi))
      have hs : 0 ≤ ∑ i ∈ P, 1/(i:ℝ) := sum_nonneg (by intros; positivity)
      have hi : (1+(1/(p:ℝ)+∑ i ∈ P, 1/(i:ℝ)))*((p-1:ℕ):ℝ) ≤ p*(1+∑ i ∈ P, 1/(i:ℝ)) := by
        rw [Nat.cast_sub pp.pos,Nat.cast_one]
        field_simp
        nlinarith
      rw [prod_insert hnot,prod_insert hnot,sum_insert hnot,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans
        (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left ih hpp.le)
  change _*(d.totient:ℝ) ≤ _
  rw [he,Nat.cast_prod,Nat.cast_prod]
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (by positivity)) h

def admissible (Y : ℕ) := (range Y).filter fun y => ¬25 ∣ (y^2).totient

lemma sparse_input (X : ℝ) : ∃ d : ℕ, 0 < d ∧ X*d.totient ≤ d ∧
    ∀ y : ℕ, ¬25 ∣ (y^2).totient → d.Coprime y := by
  obtain ⟨j,hj⟩ := inverse_large X
  have hp (p : ℕ) (h : p ∈ goodP j) := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  exact ⟨∏ p ∈ goodP j, p,prod_pos fun p h => (hp p h).pos,
    (mul_le_mul_of_nonneg_right hj (by positivity)).trans (ratio_lower _ hp),fun _ hy => avoid_prod hy⟩

lemma blocks_coprime (d k : ℕ) :
    #{x ∈ range (k*d) | d.Coprime x} = k*d.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : range (k*d+d) = range (k*d) ∪ Ico (k*d) (k*d+d) := by
      ext x; simp only [mem_range,mem_union,mem_Ico]; omega
    rw [Nat.succ_mul,hu,filter_union,
      card_union_of_disjoint,ih,Nat.filter_coprime_Ico_eq_totient,Nat.succ_mul]
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_range.mp (mem_filter.mp hx).1).not_ge (mem_Ico.mp (mem_filter.mp hy).1).1

theorem zero_input : Tendsto (fun Y : ℕ => (#(admissible Y):ℝ)/Y) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨d,hd,h,hc⟩ := sparse_input (3/ε)
  filter_upwards [eventually_ge_atTop d] with Y hy
  let k := Y/d+1
  have hY : 0 < Y := hd.trans_le hy
  have hk : Y ≤ k*d ∧ k*d ≤ 2*Y := by
    unfold k
    rw [Nat.succ_mul,mul_comm (Y/d)]
    have := Nat.mod_add_div Y d
    have := Nat.mod_lt Y hd
    omega
  have hh : #(admissible Y) ≤ k*d.totient := by
    rw [← blocks_coprime]
    apply card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hx).trans_le hk.1),hc x hx'⟩
  have h₁ : 3*(d.totient:ℝ) ≤ d*ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at h; exact h
  have h₂ : (k:ℝ)*d ≤ 2*Y := by exact_mod_cast hk.2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  have h₃ : (#(admissible Y):ℝ) ≤ k*(d.totient:ℝ) := by exact_mod_cast hh
  nlinarith only [h₃,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_right h₂ he.le,mul_pos he (Nat.cast_pos.mpr hY : 0 < (Y:ℝ))]

end Exclusion
namespace Escape
open Factorial
lemma inert {p a b : ℕ} (hp : p.Prime) (hr : p % 8 = 5) (h : p ∣ a^2+2*b^2) :
    p^2 ∣ a^2+2*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at he
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(a:ZMod p)/b,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hb)]
      linear_combination -he
    have := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp hs
    omega
  rw [hb] at he
  have ha : (a:ZMod p) = 0 := by simpa using he
  exact dvd_add (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp ha) 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hb) 2) _)

lemma exclude {p w n : ℕ} (hp : p.Prime) (hl : 5 < p) (hr : p % 8 = 5)
    (hn : n ≡ w + (5*p-1)/8 [MOD p^2]) (x z : ℕ) : n ≠ w+x^4+tri z := by
  intro e
  have hh : (2*z+1)^2+2*(2*x^2)^2 ≡ 5*p [MOD p^2] := by
    apply Nat.ModEq.add_right_cancel' (8*w)
    have ha : (2*z+1)^2+2*(2*x^2)^2 + 8*w = 8*n+1 := by
      nlinarith only [e,tri_twice z]
    rw [ha]
    exact ((hn.mul_left 8).add_right 1).trans (by
      rw [show 8*(w+(5*p-1)/8)+1 = 5*p+8*w by omega])
  have hd := inert hp hr ((hh.dvd_iff (dvd_pow_self p (by decide : (2:ℕ) ≠ 0))).mpr (dvd_mul_left _ _))
  have hh' := (hh.dvd_iff (dvd_refl _)).mp hd
  exact (Nat.le_of_dvd (by positivity) hh').not_gt (by nlinarith)


theorem avoid_finite (W : Finset ℕ) : ∃ m r : ℕ, 0 < m ∧
    ∀ n, n ≡ r [MOD m] → ∀ w ∈ W, ∀ x z, n ≠ w+x^4+tri z := by
  induction W using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,by simp⟩
  | @insert w W _ ih =>
    obtain ⟨m,r,hm,h⟩ := ih
    obtain ⟨p,hl,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (m+5)
      (by decide : (8:ℕ) ≠ 0) (by decide : Nat.Coprime 5 8)
    have hc : m.Coprime (p^2) :=
      (hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd hm hd).not_gt (by omega))).symm.pow_right _
    obtain ⟨s,hs,hs'⟩ := Nat.chineseRemainder hc r (w+(5*p-1)/8)
    refine ⟨m*p^2,s,Nat.mul_pos hm (pow_pos hp.pos 2),?_⟩
    intro n hn v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact exclude hp (by omega) hr ((hn.of_dvd (dvd_mul_left _ _)).trans hs')
    · exact h n ((hn.of_dvd (dvd_mul_right _ _)).trans hs) v hv

theorem unbounded_input (Y H B : ℕ) : ∃ n : ℕ, B+H < n ∧
    ∀ i : ℕ, i ≤ H → ∀ x y z, (x,y,z) ∈ reps (n-i) → Y < y := by
  let W := ((range (Y+1)) ×ˢ (range (H+1))).image fun v => (v.1^2).totient+v.2
  obtain ⟨m,r,hm,h⟩ := avoid_finite W
  let n := r+(B+H+1)*m
  have hn : n ≡ r [MOD m] := by simp [n,Nat.ModEq,Nat.add_mod]
  have hn' : B+H < n := by
    have := Nat.le_mul_of_pos_right (B+H+1) hm
    unfold n;omega
  refine ⟨n,hn',?_⟩
  intro i hi x y z hz
  by_contra! hy
  have hw : (y^2).totient+i ∈ W :=
    mem_image.mpr ⟨(y,i),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩
  have he : x^4+(y^2).totient+tri z=n-i := hz.2.2
  exact h n hn _ hw x z (by omega)


theorem runs (k m r H B : ℕ) (hm : 0 < m) : ∃ n, B+H < n ∧ n ≡ r [MOD m] ∧
    ∀ i ≤ H, (n-i)^k < a (n-i)^(4*k+1) := by
  let d := (H+1)*m
  have hd : H < d := Nat.le_mul_of_pos_right _ hm
  let c := B+H+1
  let e (j : ℕ) := r+(c+j)*d
  by_contra! h
  have h' (j : ℕ) : ∃ i ≤ H, a (e j-i)^(4*k+1) ≤ (e j-i)^k := by
    have hj := Nat.le_mul_of_pos_right (c+j) (by omega : 0 < d)
    exact h (e j) (by unfold e;unfold c at *;omega) (by simp [e,d,Nat.ModEq,← mul_assoc,Nat.add_mod])
  choose f hf hf' using h'
  obtain ⟨C,hC⟩ := interval_count k (show (0:ℝ)<1/(2*d) by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*C+(r+c*(d:ℝ))/d)
  have hj : J ≤ #(bad k (e J)) := by
    rw [← card_range J]
    apply card_le_card_of_injOn (fun j => e j-f j)
    · intro j hj
      have := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (mem_range.mp hj) c) (by omega : 0 < d)
      exact mem_filter.mpr ⟨mem_range.mpr (by simp only [e, card_range];omega),hf' j⟩
    · have hsep (i j : ℕ) (hij : i < j) : e i-f i < e j-f j := by
        have hh := Nat.mul_le_mul_right d (show c+i+1 ≤ c+j by omega)
        rw [Nat.succ_mul] at hh
        have := hf j
        unfold e
        omega
      exact (show StrictMono (fun j => e j-f j) from fun _ _ hij => hsep _ _ hij).injective.injOn
  have hh := (Nat.cast_le.mpr hj).trans (hC (e J))
  unfold e at hh
  push_cast at hh
  have hd' : 0 < (d:ℝ) := by positivity
  field_simp at hJ hh
  linarith


theorem large_runs (k Y H B : ℕ) : ∃ n, B+H < n ∧
    ∀ i ≤ H, (n-i)^k < a (n-i)^(4*k+1) ∧
      ∀ x y z, (x,y,z) ∈ reps (n-i) → Y < y := by
  let W := ((range (Y+1)) ×ˢ (range (H+1))).image fun v => (v.1^2).totient+v.2
  obtain ⟨m,r,hm,h⟩ := avoid_finite W
  obtain ⟨n,hn',hn,hg⟩ := runs k m r H B hm
  refine ⟨n,hn',fun i hi => ⟨hg i hi,?_⟩⟩
  intro x y z hz
  by_contra! hy
  have hw : (y^2).totient+i ∈ W :=
    mem_image.mpr ⟨(y,i),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩
  have he : x^4+(y^2).totient+tri z=n-i := hz.2.2
  exact h n hn _ hw x z (by omega)
end Escape
#print axioms Factorial.density_zero
#print axioms Certificate.finite_range
#print axioms two_in_progression
#print axioms short_interval
#print axioms Products.log_abundance
#print axioms Lift.many_modular
#print axioms Frequencies.arc_bound
#print axioms Clusters.uniform_gap
#print axioms Exact.listed_singleton
#print axioms Exclusion.zero_input
#print axioms Factorial.growth_density
#print axioms unique_in_range
#print axioms Certificate.reduce_to_tail
#print axioms Escape.unbounded_input
#print axioms Escape.large_runs
end Sun262982
