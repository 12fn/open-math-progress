import Mathlib

/-!
# The splitting of the bivariate normal density

This file proves Lemma 5 of the paper, the main step for the earth mover's correlation of a normal pair.
Read `dens`, `theta`, `phi`, `chi` and the last theorem, `splitting`.
-/

open Real Set

namespace NormalSplitting

/-- The density of the normal law with zero means, unit variances and correlation `t`. -/
noncomputable def dens (t x y : ℝ) : ℝ :=
  (2 * π * √(1 - t ^ 2))⁻¹ * exp (-(x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2)))

/-- The share of the horizontal part on the line `x = g y`. -/
noncomputable def theta (t g : ℝ) : ℝ := g * (g - t) / (1 + g ^ 2 - 2 * t * g)

/-- `φ = θ p + (1 - θ) (p - D₁)₊ - θ (p - D₂)₊`, where `D₁ = p(gy, y)` and `D₂ = p(x, x/g)`. -/
noncomputable def phi (t g x y : ℝ) : ℝ :=
  theta t g * dens t x y + (1 - theta t g) * max (dens t x y - dens t (g * y) y) 0
    - theta t g * max (dens t x y - dens t x (x / g)) 0

/-- `χ = p - φ`. -/
noncomputable def chi (t g x y : ℝ) : ℝ := dens t x y - phi t g x y

variable {t g x y y' : ℝ}

lemma dens_const_pos (h1 : t ^ 2 < 1) : 0 < (2 * π * √(1 - t ^ 2))⁻¹ := by
  have : 0 < √(1 - t ^ 2) := sqrt_pos.2 (by linarith)
  positivity

lemma dens_pos (h1 : t ^ 2 < 1) (x y : ℝ) : 0 < dens t x y :=
  mul_pos (dens_const_pos h1) (exp_pos _)

lemma dens_le_iff (h1 : t ^ 2 < 1) (x y u v : ℝ) :
    dens t x y ≤ dens t u v ↔ u ^ 2 - 2 * t * u * v + v ^ 2 ≤ x ^ 2 - 2 * t * x * y + y ^ 2 := by
  have hw : 0 < 2 * (1 - t ^ 2) := by linarith
  unfold dens
  rw [mul_le_mul_iff_right₀ (dens_const_pos h1), exp_le_exp, div_le_div_iff_of_pos_right hw]
  constructor <;> intro h <;> linarith

lemma dens_symm (t x y : ℝ) : dens t x y = dens t (-y) (-x) := by
  unfold dens; congr 3; ring

lemma c0_pos (h1 : t ^ 2 < 1) : 0 < 1 + g ^ 2 - 2 * t * g := by nlinarith [sq_nonneg (g - t)]

lemma theta_nonneg (h1 : t ^ 2 < 1) (hg : 0 < g) (htg : t ≤ g) : 0 ≤ theta t g :=
  div_nonneg (mul_nonneg hg.le (by linarith)) (c0_pos h1).le

lemma one_sub_theta (h1 : t ^ 2 < 1) : 1 - theta t g = (1 - t * g) / (1 + g ^ 2 - 2 * t * g) := by
  have := (c0_pos (g := g) h1).ne'
  unfold theta; rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]; ring

lemma theta_le_one (h1 : t ^ 2 < 1) (h : t * g ≤ 1) : theta t g ≤ 1 := by
  have := one_sub_theta (g := g) h1
  have h2 : 0 ≤ (1 - t * g) / (1 + g ^ 2 - 2 * t * g) := div_nonneg (by linarith) (c0_pos h1).le
  linarith

/-- Formula (2) of the paper. -/
lemma quad (h1 : t ^ 2 < 1) (hg : 0 < g) (x y : ℝ) :
    x ^ 2 - 2 * t * x * y + y ^ 2 =
      (1 - theta t g) * ((g * y) ^ 2 - 2 * t * (g * y) * y + y ^ 2)
        + theta t g * (x ^ 2 - 2 * t * x * (x / g) + (x / g) ^ 2) + t / g * (x - g * y) ^ 2 := by
  have := (c0_pos (g := g) h1).ne'
  rw [one_sub_theta h1]; unfold theta; field_simp; ring

/-- The two corrections do not act together, first half. -/
lemma fst_zero (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (hg : 0 < g) (htg : t ≤ g) (h : t * g ≤ 1)
    (hp : dens t x (x / g) ≤ dens t x y) :
    (1 - theta t g) * max (dens t x y - dens t (g * y) y) 0 = 0 := by
  rcases eq_or_lt_of_le (theta_le_one h1 h) with h0 | h0
  · simp [h0]
  · rw [max_eq_right, mul_zero]
    rw [sub_nonpos, dens_le_iff h1]
    rw [dens_le_iff h1] at hp
    have hq := quad h1 hg x y
    have h3 : 0 ≤ t / g * (x - g * y) ^ 2 := by positivity
    have h4 := theta_le_one h1 h
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 h0) (sub_pos.2 hc), mul_nonneg (theta_nonneg h1 hg htg) (sub_nonneg.2 hp)]

/-- Second half. -/
lemma snd_zero (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (hg : 0 < g) (htg : t ≤ g) (h : t * g ≤ 1)
    (hp : dens t (g * y) y ≤ dens t x y) :
    theta t g * max (dens t x y - dens t x (x / g)) 0 = 0 := by
  rcases eq_or_lt_of_le (theta_nonneg h1 hg htg) with h0 | h0
  · simp [← h0]
  · rw [max_eq_right, mul_zero]
    rw [sub_nonpos, dens_le_iff h1]
    rw [dens_le_iff h1] at hp
    have hq := quad h1 hg x y
    have h3 : 0 ≤ t / g * (x - g * y) ^ 2 := by positivity
    have h4 := theta_le_one h1 h
    by_contra hc
    push Not at hc
    nlinarith [mul_pos h0 (sub_pos.2 hc), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hp)]

/-- `φ` where `p ≥ D₂`. -/
lemma phi_R2 (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (hg : 0 < g) (htg : t ≤ g) (h : t * g ≤ 1)
    (hp : dens t x (x / g) ≤ dens t x y) : phi t g x y = theta t g * dens t x (x / g) := by
  unfold phi
  rw [fst_zero h1 ht hg htg h hp, max_eq_left (sub_nonneg.2 hp)]; ring

/-- `φ` where `p ≥ D₁`. -/
lemma phi_R1 (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (hg : 0 < g) (htg : t ≤ g) (h : t * g ≤ 1)
    (hp : dens t (g * y) y ≤ dens t x y) :
    phi t g x y = dens t x y - (1 - theta t g) * dens t (g * y) y := by
  unfold phi
  rw [snd_zero h1 ht hg htg h hp, max_eq_left (sub_nonneg.2 hp)]; ring

/-- `φ` where `p ≤ D₁` and `p ≤ D₂`. -/
lemma phi_R0 (hp1 : dens t x y ≤ dens t (g * y) y) (hp2 : dens t x y ≤ dens t x (x / g)) :
    phi t g x y = theta t g * dens t x y := by
  unfold phi
  rw [max_eq_right (sub_nonpos.2 hp1), max_eq_right (sub_nonpos.2 hp2)]; ring

lemma phi_bounds (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (hg : 0 < g) (htg : t ≤ g) (h : t * g ≤ 1) :
    0 ≤ phi t g x y ∧ phi t g x y ≤ dens t x y := by
  have h0 := theta_nonneg h1 hg htg
  have h2 := theta_le_one h1 h
  have p0 := dens_pos h1 x y
  have p1 := dens_pos h1 (g * y) y
  have p2 := dens_pos h1 x (x / g)
  rcases le_total (dens t (g * y) y) (dens t x y) with a | a
  · rw [phi_R1 h1 ht hg htg h a]
    constructor <;> nlinarith
  · rcases le_total (dens t x (x / g)) (dens t x y) with c | c
    · rw [phi_R2 h1 ht hg htg h c]
      constructor <;> nlinarith
    · rw [phi_R0 a c]
      constructor <;> nlinarith

/-- `p` falls in `y` for `y ≥ t x`. -/
lemma dens_anti (h1 : t ^ 2 < 1) (hy : t * x ≤ y) (hyy : y ≤ y') : dens t x y' ≤ dens t x y := by
  rw [dens_le_iff h1]; nlinarith [mul_nonneg (sub_nonneg.2 hyy) (by linarith : 0 ≤ y' + y - 2 * t * x)]

lemma hasDerivAt_G (h1 : t ^ 2 < 1) (a : ℝ) (y : ℝ) :
    HasDerivAt (fun y => dens t x y - a * dens t (g * y) y)
      ((-(y - t * x) * dens t x y + a * ((1 + g ^ 2 - 2 * t * g) * y * dens t (g * y) y)) / (1 - t ^ 2)) y := by
  have hw : (1 - t ^ 2) ≠ 0 := by linarith
  have e1 : HasDerivAt (fun y => -(x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2)))
      (-(y - t * x) / (1 - t ^ 2)) y := by
    have := (((((hasDerivAt_id y).const_mul (2 * t * x)).const_sub (x ^ 2)).add
      ((hasDerivAt_id y).pow 2)).neg).div_const (2 * (1 - t ^ 2))
    refine this.congr_deriv ?_
    simp; field_simp; ring
  have e2 : HasDerivAt (fun y => -((g * y) ^ 2 - 2 * t * (g * y) * y + y ^ 2) / (2 * (1 - t ^ 2)))
      (-((1 + g ^ 2 - 2 * t * g) * y) / (1 - t ^ 2)) y := by
    have := (((hasDerivAt_id y).pow 2).const_mul (1 + g ^ 2 - 2 * t * g)).neg.div_const (2 * (1 - t ^ 2))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · simp; field_simp
    · simp; ring
  have := (e1.exp.const_mul (2 * π * √(1 - t ^ 2))⁻¹).sub ((e2.exp.const_mul (2 * π * √(1 - t ^ 2))⁻¹).const_mul a)
  refine this.congr_deriv ?_
  unfold dens; field_simp; ring

/-- `p ≥ D₁` on `x ≤ g y` where `x + (g - 2t) y ≥ 0`. -/
lemma D1_le (h1 : t ^ 2 < 1) (hx : x ≤ g * y) (hl : 0 ≤ x + (g - 2 * t) * y) :
    dens t (g * y) y ≤ dens t x y := by
  rw [dens_le_iff h1]; nlinarith [mul_nonneg (sub_nonneg.2 hx) hl]

lemma le_D1 (h1 : t ^ 2 < 1) (hx : x ≤ g * y) (hl : x + (g - 2 * t) * y ≤ 0) :
    dens t x y ≤ dens t (g * y) y := by
  rw [dens_le_iff h1]; nlinarith [mul_nonneg (sub_nonneg.2 hx) (neg_nonneg.2 hl)]

/-- On the set `p ≥ D₁` the function `p - (1 - θ) D₁` falls in `y`. -/
lemma G_anti (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (h : t * g ≤ 1) (htg : t < g) (hg : 0 < g)
    (hx : x ≤ g * y) (hyy : y ≤ y') (hl : 0 ≤ x + (g - 2 * t) * y) (hl' : 0 ≤ x + (g - 2 * t) * y') :
    dens t x y' - (1 - theta t g) * dens t (g * y') y' ≤ dens t x y - (1 - theta t g) * dens t (g * y) y := by
  have hy0 : 0 ≤ y := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (sub_pos.2 htg) (neg_pos.2 hc)]
  have key : AntitoneOn (fun y => dens t x y - (1 - theta t g) * dens t (g * y) y) (Icc y y') := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z _ => (hasDerivAt_G h1 _ z).continuousAt.continuousWithinAt)
      (fun z _ => (hasDerivAt_G h1 _ z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    have hxz : x ≤ g * z := hx.trans (mul_le_mul_of_nonneg_left hz.1.le hg.le)
    have hlz : 0 ≤ x + (g - 2 * t) * z := by
      rcases le_total 0 (g - 2 * t) with s | s
      · nlinarith [mul_nonneg s (sub_nonneg.2 hz.1.le)]
      · nlinarith [mul_nonneg (neg_nonneg.2 s) (sub_nonneg.2 hz.2.le)]
    have hD := D1_le h1 hxz hlz
    have hz0 : 0 ≤ z := hy0.trans hz.1.le
    have hc : (1 - theta t g) * (1 + g ^ 2 - 2 * t * g) = 1 - t * g := by
      rw [one_sub_theta h1]; exact div_mul_cancel₀ _ (c0_pos h1).ne'
    rw [(hasDerivAt_G h1 _ z).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    have e : (1 - theta t g) * ((1 + g ^ 2 - 2 * t * g) * z * dens t (g * z) z)
        = (1 - t * g) * z * dens t (g * z) z := by rw [← hc]; ring
    rw [e]
    have a1 : (1 - t * g) * z * dens t (g * z) z ≤ (1 - t * g) * z * dens t x z :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (by linarith) hz0)
    have a2 : (1 - t * g) * z ≤ z - t * x := by nlinarith [mul_le_mul_of_nonneg_left hxz ht]
    nlinarith [mul_le_mul_of_nonneg_right a2 (dens_pos h1 x z).le]
  exact key (left_mem_Icc.2 hyy) (right_mem_Icc.2 hyy) hyy

lemma theta_mul_le_phi (h1 : t ^ 2 < 1) (h : t * g ≤ 1) (hp : dens t x y ≤ dens t x (x / g)) :
    theta t g * dens t x y ≤ phi t g x y := by
  unfold phi
  rw [max_eq_right (sub_nonpos.2 hp)]
  have := mul_nonneg (sub_nonneg.2 (theta_le_one h1 h)) (le_max_right (dens t x y - dens t (g * y) y) 0)
  linarith

/-- `φ` falls in `y`, outside the set `p > D₂`. -/
lemma phi_anti_A (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (hg : 0 < g) (htg : t ≤ g) (h : t * g ≤ 1)
    (hx : x ≤ g * y) (hyy : y ≤ y') (hy : t * x ≤ y) (hp : dens t x y ≤ dens t x (x / g)) :
    phi t g x y' ≤ phi t g x y := by
  have hx' : x ≤ g * y' := hx.trans (mul_le_mul_of_nonneg_left hyy hg.le)
  have h0 := theta_nonneg h1 hg htg
  have hP := dens_anti h1 hy hyy
  have low := theta_mul_le_phi h1 h hp
  rcases le_total (x + (g - 2 * t) * y') 0 with hl | hl
  · rw [phi_R0 (le_D1 h1 hx' hl) (hP.trans hp)]
    exact (mul_le_mul_of_nonneg_left hP h0).trans low
  · rcases eq_or_lt_of_le htg with e | e
    · have : y' = y := by
        subst e
        have : t * y' ≤ t * y := by nlinarith
        exact le_antisymm (le_of_mul_le_mul_left this hg) hyy
      rw [this]
    · rw [phi_R1 h1 ht hg htg h (D1_le h1 hx' hl)]
      rcases le_or_gt 0 (x + (g - 2 * t) * y) with hm | hm
      · rw [phi_R1 h1 ht hg htg h (D1_le h1 hx hm)]
        exact G_anti h1 ht h e hg hx hyy hm hl
      · have hs : 0 < g - 2 * t := by
          by_contra hc; push Not at hc
          nlinarith [mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hyy)]
        obtain ⟨z, hz⟩ : ∃ z, z = -x / (g - 2 * t) := ⟨_, rfl⟩
        have hz0 : (g - 2 * t) * z = -x := by rw [hz]; field_simp
        have z1 : y ≤ z := le_of_mul_le_mul_left (by linarith) hs
        have z2 : z ≤ y' := le_of_mul_le_mul_left (by linarith) hs
        have hxz : x ≤ g * z := hx.trans (mul_le_mul_of_nonneg_left z1 hg.le)
        have a1 := G_anti h1 ht h e hg hxz z2 (by linarith) hl
        have a2 : dens t (g * z) z = dens t x z :=
          le_antisymm (D1_le h1 hxz (by linarith)) (le_D1 h1 hxz (by linarith))
        have a3 := mul_le_mul_of_nonneg_left (dens_anti h1 hy z1) h0
        rw [a2] at a1
        linarith

lemma dens_continuous (t x : ℝ) : Continuous (dens t x) := by unfold dens; fun_prop

lemma phi_anti_B (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (hg : 0 < g) (htg : t ≤ g) (h : t * g ≤ 1)
    (hx : x ≤ g * y) (hyy : y ≤ y') (hy : t * x ≤ y) : phi t g x y' ≤ phi t g x y := by
  rcases le_total (dens t x y) (dens t x (x / g)) with hp | hp
  · exact phi_anti_A h1 ht hg htg h hx hyy hy hp
  · rw [phi_R2 h1 ht hg htg h hp]
    rcases le_total (dens t x (x / g)) (dens t x y') with hq | hq
    · rw [phi_R2 h1 ht hg htg h hq]
    · obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc' hyy (dens_continuous t x).continuousOn ⟨hq, hp⟩
      rw [← phi_R2 h1 ht hg htg h hz'.ge]
      exact phi_anti_A h1 ht hg htg h (hx.trans (mul_le_mul_of_nonneg_left hz.1 hg.le)) hz.2
        (hy.trans hz.1) hz'.le

/-- `p ≥ D₂` for `x/g ≤ y ≤ t x`. -/
lemma D2_le (h1 : t ^ 2 < 1) (hg : 0 < g) (hx : x ≤ g * y) (hy : y ≤ t * x) :
    dens t x (x / g) ≤ dens t x y := by
  have hy1 : x / g ≤ y := by rw [div_le_iff₀ hg]; linarith
  rw [dens_le_iff h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith : 0 ≤ 2 * t * x - y - x / g)]

/-- `φ` falls in `y`. Here `g` may be larger than `1`; this is used for `χ`. -/
lemma phi_anti (h1 : t ^ 2 < 1) (ht : 0 ≤ t) (hg : 0 < g) (htg : t ≤ g) (h : t * g ≤ 1)
    (hx : x ≤ g * y) (hyy : y ≤ y') : phi t g x y' ≤ phi t g x y := by
  rcases le_total (t * x) y with hy | hy
  · exact phi_anti_B h1 ht hg htg h hx hyy hy
  · rw [phi_R2 h1 ht hg htg h (D2_le h1 hg hx hy)]
    rcases le_total y' (t * x) with hy' | hy'
    · rw [phi_R2 h1 ht hg htg h (D2_le h1 hg (hx.trans (mul_le_mul_of_nonneg_left hyy hg.le)) hy')]
    · have hx2 : x ≤ g * (t * x) := hx.trans (mul_le_mul_of_nonneg_left hy hg.le)
      rw [← phi_R2 h1 ht hg htg h (D2_le h1 hg hx2 le_rfl)]
      exact phi_anti_B h1 ht hg htg h hx2 hy' le_rfl

/-- The reflection in `x = -y` exchanges `φ` for `g` and `χ` for `1/g`. -/
lemma chi_eq (h1 : t ^ 2 < 1) (hg : 0 < g) : chi t g x y = phi t g⁻¹ (-y) (-x) := by
  have e1 : dens t (g⁻¹ * -x) (-x) = dens t x (x / g) := by
    rw [dens_symm t x (x / g)]; congr 1; field_simp
  have e2 : dens t (-y) (-y / g⁻¹) = dens t (g * y) y := by
    rw [dens_symm t (g * y) y]; congr 1; field_simp
  have e3 : theta t g⁻¹ = 1 - theta t g := by
    have a := (c0_pos (g := g) h1).ne'
    have b := (c0_pos (g := g⁻¹) h1).ne'
    rw [one_sub_theta h1]; unfold theta
    rw [div_eq_div_iff b a]; field_simp; ring
  unfold chi phi
  rw [e1, e2, e3, ← dens_symm t x y]; ring

/-- **Lemma 5 of the paper.** Let `0 < g ≤ 1`, `0 ≤ t < 1`, `t ≤ g`. On the half plane `x ≤ g y` the density is a sum
`p = φ + χ` of two parts between `0` and `p`; `φ` falls in `y`, and `χ` rises in `x`. On the line `x = g y` the
parts are `θ p` and `(1 - θ) p`. -/
theorem splitting (hg : 0 < g) (hg1 : g ≤ 1) (ht : 0 ≤ t) (ht1 : t < 1) (htg : t ≤ g) :
    (∀ x y, phi t g x y + chi t g x y = dens t x y) ∧
    (∀ x y, 0 ≤ phi t g x y ∧ 0 ≤ chi t g x y) ∧
    (∀ x y y', x ≤ g * y → y ≤ y' → phi t g x y' ≤ phi t g x y) ∧
    (∀ x x' y, x ≤ x' → x' ≤ g * y → chi t g x y ≤ chi t g x' y) ∧
    (∀ y, phi t g (g * y) y = theta t g * dens t (g * y) y ∧
      chi t g (g * y) y = (1 - theta t g) * dens t (g * y) y) := by
  have h1 : t ^ 2 < 1 := by nlinarith
  have h : t * g ≤ 1 := by nlinarith
  have line : ∀ y, phi t g (g * y) y = theta t g * dens t (g * y) y := fun y => by
    have e : g * y / g = y := by field_simp
    unfold phi; rw [e]; simp
  refine ⟨fun x y => by unfold chi; ring, fun x y => ?_, fun x y y' hx hyy => phi_anti h1 ht hg htg h hx hyy,
    fun x x' y hxx hx' => ?_, fun y => ⟨line y, by unfold chi; rw [line]; ring⟩⟩
  · have := phi_bounds (x := x) (y := y) h1 ht hg htg h
    exact ⟨this.1, by unfold chi; linarith [this.2]⟩
  · rw [chi_eq h1 hg, chi_eq h1 hg]
    refine phi_anti h1 ht (inv_pos.2 hg) (htg.trans (hg1.trans ((one_le_inv₀ hg).2 hg1))) ?_ ?_ (neg_le_neg hxx)
    · rw [← div_eq_mul_inv, div_le_one hg]; exact htg
    · rw [inv_mul_eq_div, le_div_iff₀ hg]; linarith

end NormalSplitting

#print axioms NormalSplitting.splitting
