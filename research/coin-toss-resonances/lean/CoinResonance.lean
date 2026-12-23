import Mathlib

/-!
# Resonances of a coin with three different moments of inertia have measure zero

Source: Shilun Li, *Dynamics and Probability in the Toss of a Coin with Symmetric Inhomogeneous
Density*, arXiv:2310.02662v1, page 8: "We will assume that the set of `(φ₀, θ₀, I_x, I_y, I_z)`
such that (33) has a solution for some `(m₁, m₂) ∈ (1/2π) ℤ² \ {0}` has Lebesgue measure `0` in
`ℝ⁵`. The proof will be left as an open problem."

Equation (33) stands for `m₁ h(T) + m₂ g(T) = 0`, the failure of condition (24). Here `T` is the
period of the angular momentum in the frame of the coin, and `h(T)`, `g(T)` are the advances of
the angles `φ`, `ψ` in this time.

## What is taken from paper and pencil
With `a = 1/I_x > b = 1/I_y > c = 1/I_z > 0` and the energy `e`, in the acute and obtuse case
(`c < e < b`) one has `h(T) = ± 2π` and `g(T) = 2π W(e)`, with the integral `W` defined below.
**This file does not derive these two formulas from the equations of motion.**
It starts from them.

## Main statements
* `strictMonoOn_W`           : `W` is strictly increasing on `(c, b)`.
* `resonant_iff`             : `m₁ (± 2π) + m₂ (2π w) = 0` for some `(m₁, m₂) ≠ 0` iff `w ∈ ℚ`.
* `countable_resonant_phi`   : one coin, one `θ₀`: only countably many resonant `φ₀`.
* `volume_resonant_phi`      : so they have length `0` in `[0, 2π)`.
* `volume_resonant_plane`    : one coin: the resonant `(φ₀, θ₀)` have area `0`.
* `volume_resonant_five`     : the resonant `(φ₀, θ₀, I_x, I_y, I_z)` have measure `0` in `ℝ⁵`.
* `strictAntiOn_Wt`, `countable_exceptional_phi` : the same with the tumbling case (`b < e`).
-/

open MeasureTheory Set Real

namespace CoinResonance

/-! ## Definitions -/

/-- `q(φ) = a cos² φ + b sin² φ`. -/
noncomputable def q (a b φ : ℝ) : ℝ := a * cos φ ^ 2 + b * sin φ ^ 2

/-- The energy `2E/‖L‖²` for the starting angles `φ₀`, `θ₀`. -/
noncomputable def energy (a b c φ₀ θ₀ : ℝ) : ℝ := c + sin θ₀ ^ 2 * (q a b φ₀ - c)

/-- The rotation number in the acute and obtuse case:
`W(e) = (1/2π) ∫₀^{2π} q / √((q - c)(q - e)) dφ`. -/
noncomputable def W (a b c e : ℝ) : ℝ :=
  1 / (2 * π) * ∫ φ in (0 : ℝ)..(2 * π), q a b φ / √((q a b φ - c) * (q a b φ - e))

/-- The rotation number in the tumbling case, up to an integer:
`(1/2π) ∫₀^{2π} p / √((a - p)(e - p)) dχ` with `p(χ) = b cos² χ + c sin² χ`. -/
noncomputable def Wt (a b c e : ℝ) : ℝ :=
  1 / (2 * π) * ∫ χ in (0 : ℝ)..(2 * π), q b c χ / √((a - q b c χ) * (e - q b c χ))

/-- The advance `h(T)` of `φ` in one period, in the acute and obtuse case: `2π` if `θ₀ < π/2`,
otherwise `-2π`. -/
noncomputable def hT (θ₀ : ℝ) : ℝ := if θ₀ < π / 2 then 2 * π else -(2 * π)

/-- `m₁ h + m₂ g = 0` for some `(m₁, m₂) ∈ (1/2π) ℤ² \ {0}`: condition (24) of the source fails. -/
def Resonant (h g : ℝ) : Prop :=
  ∃ j k : ℤ, (j, k) ≠ (0, 0) ∧ (j / (2 * π)) * h + (k / (2 * π)) * g = 0

/-- The resonant parameters `(φ₀, θ₀, I_x, I_y, I_z)` in the acute and obtuse case. The condition
`energy < 1 / I_y` says that `θ_t` never crosses `π / 2`, see `energy_lt_iff`. -/
def resonantSet : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {x | (0 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2.1 ∧ x.2.2.2.1 < x.2.2.2.2) ∧ (0 < x.2.1 ∧ x.2.1 < π) ∧
    energy (1 / x.2.2.1) (1 / x.2.2.2.1) (1 / x.2.2.2.2) x.1 x.2.1 < 1 / x.2.2.2.1 ∧
    Resonant (hT x.2.1) (2 * π * W (1 / x.2.2.1) (1 / x.2.2.2.1) (1 / x.2.2.2.2)
      (energy (1 / x.2.2.1) (1 / x.2.2.2.1) (1 / x.2.2.2.2) x.1 x.2.1))}

/-! ## Elementary facts on `q` and the energy -/

lemma continuous_q (a b : ℝ) : Continuous (q a b) := by unfold q; fun_prop

lemma q_eq (a b φ : ℝ) : q a b φ = b + (a - b) * cos φ ^ 2 := by
  unfold q; rw [sin_sq]; ring

lemma le_q {a b : ℝ} (hab : b ≤ a) (φ : ℝ) : b ≤ q a b φ := by
  rw [q_eq]; nlinarith [mul_nonneg (sub_nonneg.2 hab) (sq_nonneg (cos φ))]

lemma q_le {a b : ℝ} (hab : b ≤ a) (φ : ℝ) : q a b φ ≤ a := by
  rw [q_eq]; nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 (cos_sq_le_one φ))]

lemma lt_energy {a b c θ : ℝ} (hbc : c < b) (hab : b ≤ a) (hθ : sin θ ≠ 0) (φ : ℝ) :
    c < energy a b c φ θ := by
  have h1 : 0 < q a b φ - c := by linarith [le_q hab φ]
  have h2 : 0 < sin θ ^ 2 := by positivity
  unfold energy; nlinarith [mul_pos h2 h1]

/-- `e < b` is the condition `c₁ > 0` of the source, with `c₁` from its formula (15). -/
theorem energy_lt_iff {a b c : ℝ} (hbc : c < b) (φ θ : ℝ) :
    energy a b c φ θ < b ↔ 0 < cos θ ^ 2 - (a - b) / (b - c) * cos φ ^ 2 * sin θ ^ 2 := by
  have h : 0 < b - c := sub_pos.2 hbc
  have key : (b - c) * (cos θ ^ 2 - (a - b) / (b - c) * cos φ ^ 2 * sin θ ^ 2)
      = b - energy a b c φ θ := by
    unfold energy; rw [q_eq, cos_sq' θ]; field_simp; ring
  rw [← sub_pos, ← key, mul_pos_iff_of_pos_left h]

/-! ## Monotonicity -/

/-- **`W` is strictly increasing on `(c, b)`.** -/
theorem strictMonoOn_W {a b c : ℝ} (hc : 0 < c) (hab : b ≤ a) :
    StrictMonoOn (W a b c) (Ioo c b) := by
  intro e he e' he' hlt
  have hb : 0 < b := hc.trans (he.1.trans he.2)
  have pos : ∀ x ∈ Ioo c b, ∀ φ, 0 < (q a b φ - c) * (q a b φ - x) := fun x hx φ =>
    mul_pos (by linarith [le_q hab φ, hx.1, hx.2]) (by linarith [le_q hab φ, hx.2])
  have cont : ∀ x ∈ Ioo c b,
      Continuous fun φ => q a b φ / √((q a b φ - c) * (q a b φ - x)) := fun x hx =>
    (continuous_q a b).div
      (((continuous_q a b).sub continuous_const).mul
        ((continuous_q a b).sub continuous_const)).sqrt
      fun φ => (sqrt_pos.2 (pos x hx φ)).ne'
  have lt : ∀ φ, q a b φ / √((q a b φ - c) * (q a b φ - e))
      < q a b φ / √((q a b φ - c) * (q a b φ - e')) := fun φ => by
    have h1 : 0 < q a b φ := hb.trans_le (le_q hab φ)
    have h2 : 0 < q a b φ - c := by linarith [le_q hab φ, he.1, he.2]
    exact div_lt_div_of_pos_left h1 (sqrt_pos.2 (pos e' he' φ))
      (sqrt_lt_sqrt (pos e' he' φ).le (mul_lt_mul_of_pos_left (by linarith) h2))
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    (cont e he).continuousOn (cont e' he').continuousOn (fun φ _ => (lt φ).le)
    ⟨0, ⟨le_rfl, by positivity⟩, lt 0⟩

/-- In the tumbling case the rotation number is strictly decreasing on `(b, ∞)`. -/
theorem strictAntiOn_Wt {a b c : ℝ} (hc : 0 < c) (hbc : c ≤ b) (hab : b < a) :
    StrictAntiOn (Wt a b c) (Ioi b) := by
  intro e he e' he' hlt
  have pos : ∀ x ∈ Ioi b, ∀ φ, 0 < (a - q b c φ) * (x - q b c φ) := fun x hx φ =>
    mul_pos (by linarith [q_le hbc φ]) (by linarith [q_le hbc φ, mem_Ioi.1 hx])
  have cont : ∀ x ∈ Ioi b,
      Continuous fun φ => q b c φ / √((a - q b c φ) * (x - q b c φ)) := fun x hx =>
    (continuous_q b c).div
      ((continuous_const.sub (continuous_q b c)).mul
        (continuous_const.sub (continuous_q b c))).sqrt
      fun φ => (sqrt_pos.2 (pos x hx φ)).ne'
  have lt : ∀ φ, q b c φ / √((a - q b c φ) * (e' - q b c φ))
      < q b c φ / √((a - q b c φ) * (e - q b c φ)) := fun φ => by
    have h1 : 0 < q b c φ := hc.trans_le (le_q hbc φ)
    have h2 : 0 < a - q b c φ := by linarith [q_le hbc φ]
    exact div_lt_div_of_pos_left h1 (sqrt_pos.2 (pos e he φ))
      (sqrt_lt_sqrt (pos e he φ).le (mul_lt_mul_of_pos_left (by linarith) h2))
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    (cont e' he').continuousOn (cont e he).continuousOn (fun φ _ => (lt φ).le)
    ⟨0, ⟨le_rfl, by positivity⟩, lt 0⟩

/-! ## Resonance means a rational rotation number -/

lemma hT_cases (θ₀ : ℝ) : hT θ₀ = 2 * π ∨ hT θ₀ = -(2 * π) := by
  unfold hT; split_ifs <;> simp

/-- For `h = 2π` (acute) or `h = -2π` (obtuse) and `g = 2π w`, there is a resonance if and only if
`w` is rational. -/
theorem resonant_iff {h w : ℝ} (hh : h = 2 * π ∨ h = -(2 * π)) :
    Resonant h (2 * π * w) ↔ ∃ r : ℚ, (r : ℝ) = w := by
  have hpi : (2 * π) ≠ 0 := by positivity
  constructor
  · rintro ⟨j, k, hjk, heq⟩
    have hk : (k : ℝ) ≠ 0 := by
      intro hk
      have hj : (j : ℝ) = 0 := by
        rcases hh with rfl | rfl <;> · rw [hk] at heq; field_simp at heq; linarith
      exact hjk (by simp only [Prod.mk.injEq]; exact ⟨by exact_mod_cast hj, by exact_mod_cast hk⟩)
    rcases hh with rfl | rfl
    · refine ⟨-j / k, ?_⟩
      push_cast; field_simp at heq ⊢; linarith
    · refine ⟨j / k, ?_⟩
      push_cast; field_simp at heq ⊢; linarith
  · rintro ⟨r, rfl⟩
    have hr : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    have hd' : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
    rcases hh with rfl | rfl
    · refine ⟨-r.num, r.den, fun h => hd' (Prod.mk.inj h).2, ?_⟩
      rw [hr]; push_cast; field_simp; ring
    · refine ⟨r.num, r.den, fun h => hd' (Prod.mk.inj h).2, ?_⟩
      rw [hr]; push_cast; field_simp; ring

/-! ## Countable sets -/

/-- An injective function takes rational values on a countable set only. -/
lemma countable_rat_values {f : ℝ → ℝ} {S : Set ℝ} (hf : InjOn f S) :
    {e | e ∈ S ∧ ∃ r : ℚ, (r : ℝ) = f e}.Countable :=
  MapsTo.countable_of_injOn (f := f) (t := range ((↑) : ℚ → ℝ)) (fun _ he => he.2)
    (hf.mono fun _ he => he.1) (countable_range _)

lemma countable_cos_eq (s : ℝ) : {x : ℝ | cos x = s}.Countable := by
  rcases eq_empty_or_nonempty {x : ℝ | cos x = s} with h | ⟨x, hx⟩
  · rw [h]; exact countable_empty
  · refine ((countable_range fun k : ℤ => 2 * k * π + x).union
      (countable_range fun k : ℤ => 2 * k * π - x)).mono fun y hy => ?_
    obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 (hx.trans hy.symm : cos x = cos y)
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩

lemma countable_cos_sq_eq (s : ℝ) : {x : ℝ | cos x ^ 2 = s}.Countable := by
  refine ((countable_cos_eq √s).union (countable_cos_eq (-√s))).mono fun x hx => ?_
  have hx : cos x ^ 2 = s := hx
  have h : cos x ^ 2 = √s ^ 2 := by rw [sq_sqrt (hx ▸ sq_nonneg _), hx]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

/-- For one `θ₀` every energy belongs to countably many `φ₀` only. -/
lemma countable_energy_eq {a b c θ : ℝ} (hab : b < a) (hθ : sin θ ≠ 0) (e : ℝ) :
    {φ | energy a b c φ θ = e}.Countable := by
  refine (countable_cos_sq_eq (((e - c) / sin θ ^ 2 + c - b) / (a - b))).mono fun φ hφ => ?_
  have hφ : energy a b c φ θ = e := hφ
  have h : a - b ≠ 0 := (sub_pos.2 hab).ne'
  change cos φ ^ 2 = _
  rw [← hφ, energy, q_eq]; field_simp; ring

lemma countable_preimage_energy {a b c θ : ℝ} (hab : b < a) (hθ : sin θ ≠ 0) {R : Set ℝ}
    (hR : R.Countable) : {φ | energy a b c φ θ ∈ R}.Countable := by
  refine (hR.biUnion fun e _ => countable_energy_eq (c := c) hab hθ e).mono fun φ hφ => ?_
  exact mem_biUnion (show energy a b c φ θ ∈ R from hφ) rfl

/-! ## One coin -/

/-- **One coin and one tilt.** Let `a > b > c > 0` and `sin θ₀ ≠ 0`. In the acute and obtuse case
(`e < b`) only countably many `φ₀` are resonant. -/
theorem countable_resonant_phi {a b c θ₀ h : ℝ} (hc : 0 < c) (hbc : c < b) (hab : b < a)
    (hθ : sin θ₀ ≠ 0) (hh : h = 2 * π ∨ h = -(2 * π)) :
    {φ₀ | energy a b c φ₀ θ₀ < b ∧
      Resonant h (2 * π * W a b c (energy a b c φ₀ θ₀))}.Countable := by
  refine (countable_preimage_energy (c := c) hab hθ
    (countable_rat_values (strictMonoOn_W hc hab.le).injOn)).mono fun φ hφ => ?_
  exact ⟨⟨lt_energy hbc hab.le hθ φ, hφ.1⟩, (resonant_iff hh).1 hφ.2⟩

/-- In particular the set of resonant `φ₀` in `[0, 2π)` has Lebesgue measure `0`. -/
theorem volume_resonant_phi {a b c θ₀ h : ℝ} (hc : 0 < c) (hbc : c < b) (hab : b < a)
    (hθ : sin θ₀ ≠ 0) (hh : h = 2 * π ∨ h = -(2 * π)) :
    volume {φ₀ | φ₀ ∈ Ico 0 (2 * π) ∧ energy a b c φ₀ θ₀ < b ∧
      Resonant h (2 * π * W a b c (energy a b c φ₀ θ₀))} = 0 :=
  ((countable_resonant_phi hc hbc hab hθ hh).mono fun _ hx => hx.2).measure_zero _

/-- **All three cases.** For one coin and one tilt, all but countably many `φ₀` are off the
separatrix `e = b` and have an irrational rotation number. -/
theorem countable_exceptional_phi {a b c θ₀ : ℝ} (hc : 0 < c) (hbc : c < b) (hab : b < a)
    (hθ : sin θ₀ ≠ 0) :
    {φ₀ | ¬ ((energy a b c φ₀ θ₀ < b ∧ Irrational (W a b c (energy a b c φ₀ θ₀))) ∨
      (b < energy a b c φ₀ θ₀ ∧ Irrational (Wt a b c (energy a b c φ₀ θ₀))))}.Countable := by
  refine (countable_preimage_energy (c := c) hab hθ
    (((countable_rat_values (strictMonoOn_W hc hab.le).injOn).union
      (countable_rat_values (strictAntiOn_Wt hc hbc.le hab).injOn)).union
        (countable_singleton b))).mono fun φ hφ => ?_
  have hφ := not_or.1 hφ
  rcases lt_trichotomy (energy a b c φ θ₀) b with h | h | h
  · exact Or.inl (Or.inl ⟨⟨lt_energy hbc hab.le hθ φ, h⟩, not_not.1 fun hi => hφ.1 ⟨h, hi⟩⟩)
  · exact Or.inr h
  · exact Or.inl (Or.inr ⟨h, not_not.1 fun hi => hφ.2 ⟨h, hi⟩⟩)

/-! ## Measurability and the statements in the plane and in `ℝ⁵` -/

/-- `W` is a measurable function of `(a, b, c, e)`. -/
lemma measurable_W : Measurable fun y : ℝ × ℝ × ℝ × ℝ => W y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  have hF : Measurable fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      q z.1.1 z.1.2.1 z.2 / √((q z.1.1 z.1.2.1 z.2 - z.1.2.2.1)
        * (q z.1.1 z.1.2.1 z.2 - z.1.2.2.2)) := by
    unfold q; fun_prop
  have h := (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (2 * π)))).measurable
  unfold W
  simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  exact h.const_mul _

lemma measurableSet_resonantSet : MeasurableSet resonantSet := by
  have hE : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ =>
      energy (1 / x.2.2.1) (1 / x.2.2.2.1) (1 / x.2.2.2.2) x.1 x.2.1 := by
    unfold energy q; fun_prop
  have hW : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ =>
      W (1 / x.2.2.1) (1 / x.2.2.2.1) (1 / x.2.2.2.2)
        (energy (1 / x.2.2.1) (1 / x.2.2.2.1) (1 / x.2.2.2.2) x.1 x.2.1) :=
    measurable_W.comp (f := fun x : ℝ × ℝ × ℝ × ℝ × ℝ => ((1 / x.2.2.1, 1 / x.2.2.2.1,
      1 / x.2.2.2.2, energy (1 / x.2.2.1) (1 / x.2.2.2.1) (1 / x.2.2.2.2) x.1 x.2.1) :
        ℝ × ℝ × ℝ × ℝ)) (by fun_prop)
  unfold resonantSet
  simp only [resonant_iff (hT_cases _), Set.ofPred_and]
  refine .inter (.inter (measurableSet_lt ?_ ?_) (.inter (measurableSet_lt ?_ ?_)
    (measurableSet_lt ?_ ?_))) (.inter (.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_))
    (.inter (measurableSet_lt hE ?_) (hW (countable_range ((↑) : ℚ → ℝ)).measurableSet)))
  all_goals fun_prop

/-- **One coin.** The resonant pairs `(φ₀, θ₀)` of the acute and obtuse case have area `0`. -/
theorem volume_resonant_plane {a b c : ℝ} (hc : 0 < c) (hbc : c < b) (hab : b < a) :
    volume {x : ℝ × ℝ | (0 < x.2 ∧ x.2 < π) ∧ energy a b c x.1 x.2 < b ∧
      Resonant (hT x.2) (2 * π * W a b c (energy a b c x.1 x.2))} = 0 := by
  have hE : Measurable fun x : ℝ × ℝ => energy a b c x.1 x.2 := by unfold energy q; fun_prop
  have hW : Measurable fun x : ℝ × ℝ => W a b c (energy a b c x.1 x.2) :=
    measurable_W.comp (f := fun x : ℝ × ℝ => ((a, b, c, energy a b c x.1 x.2) :
      ℝ × ℝ × ℝ × ℝ)) (by fun_prop)
  have hm : MeasurableSet {x : ℝ × ℝ | (0 < x.2 ∧ x.2 < π) ∧ energy a b c x.1 x.2 < b ∧
      Resonant (hT x.2) (2 * π * W a b c (energy a b c x.1 x.2))} := by
    simp only [resonant_iff (hT_cases _), Set.ofPred_and]
    refine .inter (.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_))
      (.inter (measurableSet_lt hE ?_) (hW (countable_range ((↑) : ℚ → ℝ)).measurableSet))
    all_goals fun_prop
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  refine (lintegral_congr fun θ => ?_).trans lintegral_zero
  by_cases hθ : 0 < θ ∧ θ < π
  · exact ((countable_resonant_phi hc hbc hab (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' (hT_cases θ)).mono
      fun φ hφ => hφ.2).measure_zero _
  · exact measure_mono_null (fun φ hφ => hθ hφ.1) measure_empty

/-- **The open statement of the source, acute and obtuse case.** The resonant parameters
`(φ₀, θ₀, I_x, I_y, I_z)` have Lebesgue measure `0` in `ℝ⁵`. -/
theorem volume_resonant_five : volume resonantSet = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm measurableSet_resonantSet]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  by_cases hy : (0 < y.2.1 ∧ y.2.1 < y.2.2.1 ∧ y.2.2.1 < y.2.2.2) ∧ (0 < y.1 ∧ y.1 < π)
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hy
    exact ((countable_resonant_phi (one_div_pos.2 (h1.trans (h2.trans h3)))
      (one_div_lt_one_div_of_lt (h1.trans h2) h3) (one_div_lt_one_div_of_lt h1 h2)
      (sin_pos_of_pos_of_lt_pi h4 h5).ne' (hT_cases y.1)).mono fun φ hφ => hφ.2.2).measure_zero _
  · exact measure_mono_null (fun φ hφ => hy ⟨hφ.1, hφ.2.1⟩) measure_empty

end CoinResonance

#print axioms CoinResonance.energy_lt_iff
#print axioms CoinResonance.strictMonoOn_W
#print axioms CoinResonance.strictAntiOn_Wt
#print axioms CoinResonance.resonant_iff
#print axioms CoinResonance.countable_resonant_phi
#print axioms CoinResonance.volume_resonant_phi
#print axioms CoinResonance.countable_exceptional_phi
#print axioms CoinResonance.volume_resonant_plane
#print axioms CoinResonance.volume_resonant_five
