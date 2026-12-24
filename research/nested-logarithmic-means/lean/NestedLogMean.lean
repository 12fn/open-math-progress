import Mathlib

/-!
# The nested weighted logarithmic mean is at least the logarithmic mean

S. Furuichi and M. Eghbali Amlashi, More results on weighted means, J. Math. Inequal. 16 (2022)
1645-1659, conjecture (36): `L(a,b) ≤ L(L_v(a,b), L_{1-v}(a,b))` for `a, b > 0`, `0 ≤ v ≤ 1`.

`conjecture36` is the statement as printed. `strict` and `equality` say when equality holds.
With `a = e^(r+x)`, `b = e^(r-x)`, `w = 1 - 2v` the claim becomes `Phi w x > 0`. The derivative of
`Phi` factors into `K1` and `K2`, and both are positive because their derivatives are.
-/

open Real Filter Topology

namespace NestedLogMean

/-! ## The inequality in the variables `x` and `w` -/

/-- `S = x (1-w^2) (p+q)/2`, where `p` and `q` are the two weighted means of `e^x` and `e^(-x)`. -/
noncomputable def S (w x : ℝ) : ℝ := (1 + w ^ 2) * sinh x - 2 * w * sinh (w * x)

/-- `D = x (1-w^2) (p-q)/2`. -/
noncomputable def D (w x : ℝ) : ℝ := 2 * w * (cosh x - cosh (w * x))

/-- `S + D`, written with exponentials. -/
lemma S_add_D (w x : ℝ) : S w x + D w x =
    ((1 + w) ^ 2 * (exp x - exp (w * x)) + (1 - w) ^ 2 * (exp (w * x) - exp (-x))) / 2 := by
  simp only [S, D, sinh_eq, cosh_eq]; ring

/-- `S - D`, written with exponentials. -/
lemma S_sub_D (w x : ℝ) : S w x - D w x =
    ((1 - w) ^ 2 * (exp x - exp (-(w * x))) + (1 + w) ^ 2 * (exp (-(w * x)) - exp (-x))) / 2 := by
  simp only [S, D, sinh_eq, cosh_eq]; ring

lemma S_add_D_pos {w x : ℝ} (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) : 0 < S w x + D w x := by
  rw [S_add_D]
  have h1 : exp (w * x) < exp x := exp_lt_exp.2 (by nlinarith)
  have h2 : exp (-x) < exp (w * x) := exp_lt_exp.2 (by nlinarith)
  have h3 : 0 < 1 - w := by linarith
  have := mul_pos (pow_pos (by linarith : 0 < 1 + w) 2) (sub_pos.2 h1)
  have := mul_pos (pow_pos h3 2) (sub_pos.2 h2)
  linarith

lemma S_sub_D_pos {w x : ℝ} (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) : 0 < S w x - D w x := by
  rw [S_sub_D]
  have h1 : exp (-(w * x)) < exp x := exp_lt_exp.2 (by nlinarith)
  have h2 : exp (-x) < exp (-(w * x)) := exp_lt_exp.2 (by nlinarith)
  have h3 : 0 < 1 - w := by linarith
  have := mul_pos (pow_pos (by linarith : 0 < 1 + w) 2) (sub_pos.2 h2)
  have := mul_pos (pow_pos h3 2) (sub_pos.2 h1)
  linarith

lemma hasDerivAt_sinh_mul (w x : ℝ) : HasDerivAt (fun y => sinh (w * y)) (w * cosh (w * x)) x := by
  have := (hasDerivAt_mul_const (x := x) w).sinh
  simpa [mul_comm] using this

lemma hasDerivAt_cosh_mul (w x : ℝ) : HasDerivAt (fun y => cosh (w * y)) (w * sinh (w * x)) x := by
  have := (hasDerivAt_mul_const (x := x) w).cosh
  simpa [mul_comm] using this

lemma hasDerivAt_S (w x : ℝ) :
    HasDerivAt (S w) ((1 + w ^ 2) * cosh x - 2 * w ^ 2 * cosh (w * x)) x :=
  (((hasDerivAt_sinh x).const_mul (1 + w ^ 2)).sub
    ((hasDerivAt_sinh_mul w x).const_mul (2 * w))).congr_deriv (by ring)

lemma hasDerivAt_D (w x : ℝ) : HasDerivAt (D w) (2 * w * (sinh x - w * sinh (w * x))) x :=
  ((hasDerivAt_cosh x).sub (hasDerivAt_cosh_mul w x)).const_mul (2 * w)

/-- A function that is 0 at 0 and has a positive derivative for `x > 0` is positive for `x > 0`. -/
lemma pos_of_deriv_pos {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hp : ∀ x, 0 < x → 0 < f' x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have h : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      exact hp y hy
  have := h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
  rwa [h0] at this

noncomputable def k (w x : ℝ) : ℝ := cosh x * sinh (w * x) - w * (sinh x * cosh (w * x))

noncomputable def K1 (w x : ℝ) : ℝ :=
  (1 + w ^ 2) * (sinh x * sinh (w * x)) - 2 * w * (cosh x * cosh (w * x) - 1)

noncomputable def K2 (w x : ℝ) : ℝ :=
  (1 - w ^ 2) * sinh x ^ 2 - 2 * (cosh x * cosh (w * x) - 1 - w * (sinh x * sinh (w * x)))

lemma k_pos {w x : ℝ} (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) : 0 < k w x := by
  refine pos_of_deriv_pos (f := k w) (f' := fun x => (1 - w ^ 2) * (sinh x * sinh (w * x)))
    (by simp [k]) (fun y => ?_) (fun y hy => ?_) hx
  · exact (((hasDerivAt_cosh y).mul (hasDerivAt_sinh_mul w y)).sub
      (((hasDerivAt_sinh y).mul (hasDerivAt_cosh_mul w y)).const_mul w)).congr_deriv (by ring)
  · have h1 := sinh_pos_iff.2 hy
    have h2 := sinh_pos_iff.2 (mul_pos hw hy)
    have h3 : 0 < 1 - w ^ 2 := by nlinarith
    positivity

lemma K1_pos {w x : ℝ} (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) : 0 < K1 w x := by
  refine pos_of_deriv_pos (f := K1 w) (f' := fun x => (1 - w ^ 2) * k w x)
    (by simp [K1]) (fun y => ?_) (fun y hy => ?_) hx
  · exact ((((hasDerivAt_sinh y).mul (hasDerivAt_sinh_mul w y)).const_mul (1 + w ^ 2)).sub
      ((((hasDerivAt_cosh y).mul (hasDerivAt_cosh_mul w y)).sub_const 1).const_mul
        (2 * w))).congr_deriv (by simp only [k]; ring)
  · have h3 : 0 < 1 - w ^ 2 := by nlinarith
    exact mul_pos h3 (k_pos hw hw1 hy)

lemma K2_pos {w x : ℝ} (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) : 0 < K2 w x := by
  refine pos_of_deriv_pos (f := K2 w)
    (f' := fun x => 2 * (1 - w ^ 2) * (sinh x * (cosh x - cosh (w * x))))
    (by simp [K2]) (fun y => ?_) (fun y hy => ?_) hx
  · exact ((((hasDerivAt_sinh y).pow 2).const_mul (1 - w ^ 2)).sub
      ((((((hasDerivAt_cosh y).mul (hasDerivAt_cosh_mul w y)).sub_const 1).sub
        (((hasDerivAt_sinh y).mul (hasDerivAt_sinh_mul w y)).const_mul w))).const_mul
          2)).congr_deriv (by push_cast; ring)
  · have h1 := sinh_pos_iff.2 hy
    have h2 : cosh (w * y) < cosh y := by
      rw [cosh_lt_cosh, abs_of_pos (mul_pos hw hy), abs_of_pos hy]; nlinarith
    have h3 : 0 < 1 - w ^ 2 := by nlinarith
    have h4 := sub_pos.2 h2
    positivity

/-- `Phi x = Y - artanh (D/S)` with `Y = D/((1-w^2) sinh x)`. -/
noncomputable def Phi (w x : ℝ) : ℝ :=
  D w x / ((1 - w ^ 2) * sinh x) - log ((S w x + D w x) / (S w x - D w x)) / 2

/-- The derivative of `Phi` is a product of positive factors. -/
lemma hasDerivAt_Phi {w x : ℝ} (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) :
    HasDerivAt (Phi w) (4 * w ^ 2 * K1 w x * K2 w x /
      ((1 - w ^ 2) * sinh x ^ 2 * ((S w x + D w x) * (S w x - D w x)))) x := by
  have hp := S_add_D_pos hw hw1 hx
  have hm := S_sub_D_pos hw hw1 hx
  have hs := sinh_pos_iff.2 hx
  have h3 : 0 < 1 - w ^ 2 := by nlinarith
  have hS := hasDerivAt_S w x
  have hD := hasDerivAt_D w x
  have h1 := hD.div ((hasDerivAt_sinh x).const_mul (1 - w ^ 2)) (by positivity)
  have h2 := (((hS.add hD).div (hS.sub hD) hm.ne').log (div_pos hp hm).ne').div_const 2
  refine (h1.sub h2).congr_deriv ?_
  have hc : cosh x ^ 2 = 1 + sinh x ^ 2 := by have := cosh_sq x; linarith
  have hd : cosh (w * x) ^ 2 = 1 + sinh (w * x) ^ 2 := by have := cosh_sq (w * x); linarith
  have a1 : 2 * w * (sinh x - w * sinh (w * x)) * sinh x - D w x * cosh x =
      2 * w * (cosh x * cosh (w * x) - 1 - w * (sinh x * sinh (w * x))) := by
    simp only [D]; linear_combination (-2 * w) * hc
  have a2 : S w x * (2 * w * (sinh x - w * sinh (w * x))) -
      D w x * ((1 + w ^ 2) * cosh x - 2 * w ^ 2 * cosh (w * x)) =
      2 * w * ((1 + 3 * w ^ 2) * (cosh x * cosh (w * x) - 1) -
        w * (3 + w ^ 2) * (sinh x * sinh (w * x))) := by
    simp only [S, D]; linear_combination (-2 * w * (1 + w ^ 2)) * hc - 4 * w ^ 3 * hd
  have a3 : (S w x + D w x) * (S w x - D w x) = (1 - w ^ 2) ^ 2 * sinh x ^ 2 +
      8 * w ^ 2 * (cosh x * cosh (w * x) - 1) -
      4 * w * (1 + w ^ 2) * (sinh x * sinh (w * x)) := by
    simp only [S, D]; linear_combination (-4 * w ^ 2) * hc - 4 * w ^ 2 * hd
  have hE := mul_pos hp hm
  simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply]
  trans (2 * w * (sinh x - w * sinh (w * x)) * sinh x - D w x * cosh x) /
      ((1 - w ^ 2) * sinh x ^ 2) -
    (S w x * (2 * w * (sinh x - w * sinh (w * x))) -
      D w x * ((1 + w ^ 2) * cosh x - 2 * w ^ 2 * cosh (w * x))) /
      ((S w x + D w x) * (S w x - D w x))
  · field_simp
    ring
  · rw [a1, a2, div_sub_div _ _ (by positivity) hE.ne']
    congr 1
    rw [a3]
    simp only [K1, K2]
    ring

/-- `f(x)/x` tends to the derivative at 0, if `f(0) = 0`. -/
lemma tendsto_div_self {f : ℝ → ℝ} {c : ℝ} (h0 : f 0 = 0) (h : HasDerivAt f c 0) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 c) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 h).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => (ne_of_gt hx : x ≠ 0)))
  refine h1.congr (fun x => ?_)
  simp [h0, div_eq_inv_mul]

lemma tendsto_Phi {w : ℝ} (hw : 0 < w) (hw1 : w < 1) : Tendsto (Phi w) (𝓝[>] 0) (𝓝 0) := by
  have h3 : 0 < 1 - w ^ 2 := by nlinarith
  have hS := tendsto_div_self (by simp [S]) (hasDerivAt_S w 0)
  have hD := tendsto_div_self (by simp [D]) (hasDerivAt_D w 0)
  have hs := tendsto_div_self sinh_zero (hasDerivAt_sinh 0)
  have e1 : (1 + w ^ 2) * cosh 0 - 2 * w ^ 2 * cosh (w * 0) = 1 - w ^ 2 := by simp; ring
  have e2 : 2 * w * (sinh 0 - w * sinh (w * 0)) = 0 := by simp
  rw [e1] at hS
  rw [e2] at hD
  rw [cosh_zero] at hs
  have h1 := hD.div (hs.const_mul (1 - w ^ 2)) (by simpa using h3.ne')
  have h2 := (((hS.add hD).div (hS.sub hD) (by simpa using h3.ne')).log
    (by simpa using h3.ne')).div_const 2
  have h := h1.sub h2
  have e : (0 : ℝ) / ((1 - w ^ 2) * 1) - log ((1 - w ^ 2 + 0) / (1 - w ^ 2 - 0)) / 2 = 0 := by
    simp [div_self h3.ne']
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  simp only [Phi, Pi.div_apply]
  rw [← add_div, ← sub_div, div_div_div_cancel_right₀ hx.ne', ← mul_div_assoc,
    div_div_div_cancel_right₀ hx.ne']

theorem Phi_pos {w x : ℝ} (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) : 0 < Phi w x := by
  have hd : ∀ y, 0 < y → 0 < 4 * w ^ 2 * K1 w y * K2 w y /
      ((1 - w ^ 2) * sinh y ^ 2 * ((S w y + D w y) * (S w y - D w y))) := by
    intro y hy
    have := K1_pos hw hw1 hy
    have := K2_pos hw hw1 hy
    have := S_add_D_pos hw hw1 hy
    have := S_sub_D_pos hw hw1 hy
    have := sinh_pos_iff.2 hy
    have h3 : 0 < 1 - w ^ 2 := by nlinarith
    positivity
  have hm : StrictMonoOn (Phi w) (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun y hy => (hasDerivAt_Phi hw hw1 hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      rw [(hasDerivAt_Phi hw hw1 hy).deriv]
      exact hd y hy
  have h2 : 0 < x / 2 := by positivity
  have h0 : 0 ≤ Phi w (x / 2) := by
    refine le_of_tendsto (tendsto_Phi hw hw1) ?_
    filter_upwards [Ioo_mem_nhdsGT h2] with y hy
    exact (hm hy.1 h2 hy.2).le
  exact h0.trans_lt (hm h2 hx (by linarith))

/-! ## The means -/

/-- The logarithmic mean, (1) in the paper. -/
noncomputable def L (a b : ℝ) : ℝ := if a = b then a else (a - b) / (log a - log b)

/-- The weighted logarithmic mean, (5) in the paper, with its limits at `v = 0`, `v = 1`, `a = b`. -/
noncomputable def Lw (v a b : ℝ) : ℝ :=
  if a = b then a else if v = 0 then a else if v = 1 then b else
    1 / (log a - log b) * ((1 - v) / v * (a - a ^ (1 - v) * b ^ v) +
      v / (1 - v) * (a ^ (1 - v) * b ^ v - b))

lemma L_comm (a b : ℝ) : L a b = L b a := by
  unfold L
  by_cases h : a = b
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), ← neg_sub b a, ← neg_sub (log b), neg_div_neg_eq]

lemma Lw_swap (v a b : ℝ) : Lw (1 - v) b a = Lw v a b := by
  unfold Lw
  by_cases h : a = b
  · simp [h]
  rw [if_neg h, if_neg (Ne.symm h)]
  by_cases h0 : v = 0
  · simp [h0]
  by_cases h1 : v = 1
  · simp [h1]
  rw [if_neg (by contrapose! h1; linarith), if_neg (by contrapose! h0; linarith), if_neg h0,
    if_neg h1, ← neg_sub (log a), sub_sub_cancel, mul_comm (b ^ v), one_div, one_div, inv_neg]
  ring

/-- `v = 1/2` gives the ordinary logarithmic mean. -/
lemma Lw_half (a b : ℝ) : Lw (1 / 2) a b = L a b := by
  unfold Lw L
  by_cases h : a = b
  · simp [h]
  rw [if_neg h, if_neg h, if_neg (by norm_num), if_neg (by norm_num)]
  norm_num
  ring

/-- The weighted mean of `e^(r+x)` and `e^(r-x)`. -/
lemma Lw_exp {w x : ℝ} (r : ℝ) (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) :
    Lw ((1 - w) / 2) (exp (r + x)) (exp (r - x)) =
      exp r * (S w x + D w x) / (x * (1 - w ^ 2)) := by
  have hne : exp (r + x) ≠ exp (r - x) := fun h => by have := exp_injective h; linarith
  have h1 : 1 - w ≠ 0 := by linarith
  have h2 : 1 + w ≠ 0 := by linarith
  have h3 : 1 - w ^ 2 ≠ 0 := by
    rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]; exact mul_ne_zero h1 h2
  have hg : exp (r + x) ^ (1 - (1 - w) / 2) * exp (r - x) ^ ((1 - w) / 2) =
      exp r * exp (w * x) := by
    rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add]; congr 1; ring
  unfold Lw
  rw [if_neg hne, if_neg (by contrapose! h1; linarith), if_neg (by contrapose! h2; linarith), hg,
    log_exp, log_exp, S_add_D, sub_eq_add_neg r x, exp_add, exp_add,
    show 1 - (1 - w) / 2 = (1 + w) / 2 by ring, show r + x - (r + -x) = 2 * x by ring,
    show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
  field_simp

lemma Lw_exp' {w x : ℝ} (r : ℝ) (hw : 0 < w) (hw1 : w < 1) (hx : 0 < x) :
    Lw (1 - (1 - w) / 2) (exp (r + x)) (exp (r - x)) =
      exp r * (S w x - D w x) / (x * (1 - w ^ 2)) := by
  have hne : exp (r + x) ≠ exp (r - x) := fun h => by have := exp_injective h; linarith
  have h1 : 1 - w ≠ 0 := by linarith
  have h2 : 1 + w ≠ 0 := by linarith
  have h3 : 1 - w ^ 2 ≠ 0 := by
    rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]; exact mul_ne_zero h1 h2
  have hg : exp (r + x) ^ ((1 - w) / 2) * exp (r - x) ^ ((1 + w) / 2) =
      exp r * exp (-(w * x)) := by
    rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add]; congr 1; ring
  rw [show 1 - (1 - w) / 2 = (1 + w) / 2 by ring]
  unfold Lw
  rw [if_neg hne, if_neg (by contrapose! h2; linarith), if_neg (by contrapose! h1; linarith),
    show 1 - (1 + w) / 2 = (1 - w) / 2 by ring, hg,
    log_exp, log_exp, S_sub_D, sub_eq_add_neg r x, exp_add, exp_add,
    show r + x - (r + -x) = 2 * x by ring,
    show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
  field_simp

/-- The strict inequality for `a > b` and `v < 1/2`. -/
lemma strict_aux {a b v : ℝ} (hb : 0 < b) (hab : b < a) (hv : 0 < v) (hv1 : v < 1 / 2) :
    L a b < L (Lw v a b) (Lw (1 - v) a b) := by
  have ha : 0 < a := hb.trans hab
  obtain ⟨r, hr⟩ : ∃ r, r = (log a + log b) / 2 := ⟨_, rfl⟩
  obtain ⟨x, hxe⟩ : ∃ x, x = (log a - log b) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hwe⟩ : ∃ w, w = 1 - 2 * v := ⟨_, rfl⟩
  have hx : 0 < x := by have := log_lt_log hb hab; linarith
  have hw : 0 < w := by linarith
  have hw1 : w < 1 := by linarith
  have ea : a = exp (r + x) := by rw [show r + x = log a by linarith, exp_log ha]
  have eb : b = exp (r - x) := by rw [show r - x = log b by linarith, exp_log hb]
  have ev : v = (1 - w) / 2 := by linarith
  have h3 : 0 < 1 - w ^ 2 := by nlinarith
  have hp := S_add_D_pos hw hw1 hx
  have hm := S_sub_D_pos hw hw1 hx
  have hs := sinh_pos_iff.2 hx
  have hD : 0 < D w x := by
    have h2 : cosh (w * x) < cosh x := by
      rw [cosh_lt_cosh, abs_of_pos (mul_pos hw hx), abs_of_pos hx]; nlinarith
    have := sub_pos.2 h2
    unfold D; positivity
  have he := exp_pos r
  have hPhi := Phi_pos hw hw1 hx
  have hlog : 0 < log ((S w x + D w x) / (S w x - D w x)) :=
    log_pos ((one_lt_div hm).2 (by linarith))
  -- the left side
  have hL : L a b = exp r * sinh x / x := by
    have hne : exp (r + x) ≠ exp (r - x) := fun h => by have := exp_injective h; linarith
    rw [ea, eb]
    unfold L
    rw [if_neg hne, log_exp, log_exp, sub_eq_add_neg r x, exp_add, exp_add, sinh_eq,
      show r + x - (r + -x) = 2 * x by ring]
    field_simp
  -- the right side
  have hR : L (Lw v a b) (Lw (1 - v) a b) =
      exp r * (2 * D w x) / (x * (1 - w ^ 2)) / log ((S w x + D w x) / (S w x - D w x)) := by
    rw [ev, ea, eb, Lw_exp r hw hw1 hx, Lw_exp' r hw hw1 hx]
    unfold L
    have hlt : exp r * (S w x - D w x) / (x * (1 - w ^ 2)) <
        exp r * (S w x + D w x) / (x * (1 - w ^ 2)) := by
      gcongr; linarith
    rw [if_neg hlt.ne', ← log_div (by positivity) (by positivity),
      div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ he.ne']
    congr 1
    ring
  rw [hL, hR, lt_div_iff₀ hlog]
  unfold Phi at hPhi
  have h4 : log ((S w x + D w x) / (S w x - D w x)) < 2 * (D w x / ((1 - w ^ 2) * sinh x)) := by
    linarith
  calc exp r * sinh x / x * log ((S w x + D w x) / (S w x - D w x))
      < exp r * sinh x / x * (2 * (D w x / ((1 - w ^ 2) * sinh x))) := by gcongr
    _ = _ := by field_simp

/-- **Strictness.** The inequality (36) is strict except for `a = b` and `v = 0, 1/2, 1`. -/
theorem strict {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hv : 0 < v) (hv1 : v < 1)
    (hv2 : v ≠ 1 / 2) : L a b < L (Lw v a b) (Lw (1 - v) a b) := by
  wlog h : b < a generalizing a b v
  · have h' : a < b := lt_of_le_of_ne (not_lt.1 h) hab
    have := this (v := 1 - v) hb ha hab.symm (by linarith) (by linarith)
      (by contrapose! hv2; linarith) h'
    rw [Lw_swap, L_comm b a, Lw_swap] at this
    exact this
  wlog h2 : v < 1 / 2 generalizing v
  · have h' : 1 / 2 < v := lt_of_le_of_ne (not_lt.1 h2) hv2.symm
    have := this (v := 1 - v) (by linarith) (by linarith) (by contrapose! hv2; linarith)
      (by linarith)
    rwa [sub_sub_cancel, L_comm (Lw (1 - v) a b)] at this
  exact strict_aux hb h hv h2

/-- In the remaining cases both sides are equal. -/
theorem equality {a b v : ℝ} (h : a = b ∨ v = 0 ∨ v = 1 / 2 ∨ v = 1) :
    L (Lw v a b) (Lw (1 - v) a b) = L a b := by
  rcases h with rfl | rfl | rfl | rfl
  · simp [Lw]
  · by_cases h : a = b <;> simp [Lw, h]
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Lw_half]
    simp [L]
  · by_cases h : a = b
    · simp [Lw, h]
    · rw [L_comm a b]; simp [Lw, h]

/-- **Conjecture (36)** of Furuichi and Eghbali Amlashi. -/
theorem conjecture36 {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    L a b ≤ L (Lw v a b) (Lw (1 - v) a b) := by
  by_cases h : a = b ∨ v = 0 ∨ v = 1 / 2 ∨ v = 1
  · exact (equality h).ge
  · push Not at h
    exact (strict ha hb h.1 (lt_of_le_of_ne hv h.2.1.symm) (lt_of_le_of_ne hv1 h.2.2.2)
      h.2.2.1).le

/-! ## The sharper chain for (24) and (25), and the limits in the definition -/

/-- The curve `a^t b^(1-t)`, written with exponentials. -/
noncomputable def g (a b t : ℝ) : ℝ := exp (log b + t * (log a - log b))

lemma continuous_g (a b : ℝ) : Continuous (g a b) := by unfold g; fun_prop

lemma integral_g {a b : ℝ} (h : log a - log b ≠ 0) (c d : ℝ) :
    ∫ t in c..d, g a b t = (g a b d - g a b c) / (log a - log b) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => g a b t / (log a - log b)) (f' := g a b) (fun t _ => ?_)
    ((continuous_g a b).intervalIntegrable _ _)]
  · ring
  · have := ((((hasDerivAt_id t).mul_const (log a - log b)).const_add (log b)).exp).div_const
      (log a - log b)
    refine this.congr_deriv ?_
    simp only [g, id]
    field_simp

lemma g_one {a b : ℝ} (ha : 0 < a) : g a b 1 = a := by simp [g, exp_log ha]

lemma g_zero {a b : ℝ} (hb : 0 < b) : g a b 0 = b := by simp [g, exp_log hb]

lemma g_mid {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : ℝ) :
    g a b (1 - v) = a ^ (1 - v) * b ^ v := by
  rw [rpow_def_of_pos ha, rpow_def_of_pos hb, ← exp_add, g]; congr 1; ring

lemma log_sub_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) : log a - log b ≠ 0 :=
  fun h' => h (log_injOn_pos ha hb (sub_eq_zero.1 h'))

/-- (1) in the paper: the logarithmic mean is the average of `a^t b^(1-t)` over `0 ≤ t ≤ 1`. -/
theorem L_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    L a b = ∫ t in (0 : ℝ)..1, g a b t := by
  by_cases h : a = b
  · subst h; simp [L, g, exp_log ha]
  · rw [integral_g (log_sub_ne ha hb h), g_one ha, g_zero hb, L, if_neg h]

/-- The weighted mean gives the part `t > 1 - v` the weight `1 - v` and the rest the weight `v`. -/
theorem Lw_eq_integral {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (hv1 : v < 1) :
    Lw v a b = (1 - v) / v * (∫ t in (1 - v)..1, g a b t) +
      v / (1 - v) * (∫ t in (0 : ℝ)..(1 - v), g a b t) := by
  have h1 : 1 - v ≠ 0 := by linarith
  by_cases h : a = b
  · subst h
    simp only [Lw, g, sub_self, mul_zero, add_zero, exp_log ha, intervalIntegral.integral_const,
      smul_eq_mul, if_true]
    field_simp
    ring
  · have := log_sub_ne ha hb h
    rw [integral_g this, integral_g this, g_one ha, g_zero hb, g_mid ha hb, Lw, if_neg h,
      if_neg hv.ne', if_neg hv1.ne]
    ring

lemma g_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    g a b t ≤ t * a + (1 - t) * b := by
  have := convexOn_exp.2 (Set.mem_univ (log a)) (Set.mem_univ (log b)) h0
    (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul, exp_log ha, exp_log hb] at this
  refine le_trans (le_of_eq ?_) this
  unfold g; congr 1; ring

lemma integral_g_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ c) (hcd : c ≤ d)
    (h1 : d ≤ 1) :
    ∫ t in c..d, g a b t ≤ (d ^ 2 - c ^ 2) / 2 * (a - b) + (d - c) * b := by
  have h : ∫ t in c..d, (t * (a - b) + b) = (d ^ 2 - c ^ 2) / 2 * (a - b) + (d - c) * b := by
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ => t * (a - b)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [← h]
  refine intervalIntegral.integral_mono_on hcd ((continuous_g a b).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => t * (a - b) + b).intervalIntegrable _ _) (fun t ht => ?_)
  have := g_le ha hb (h0.trans ht.1) (ht.2.trans h1)
  linarith

/-- The logarithmic mean is at most the arithmetic mean. -/
theorem L_le_A {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : L a b ≤ (a + b) / 2 := by
  have := integral_g_le ha hb le_rfl zero_le_one le_rfl
  rw [L_eq_integral ha hb]; linarith

/-- The weighted logarithmic mean is at most the weighted arithmetic mean, in (8) of the paper. -/
theorem Lw_le_Aw {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    Lw v a b ≤ (1 - v) * a + v * b := by
  rcases hv.eq_or_lt with rfl | hv
  · by_cases h : a = b <;> simp [Lw, h]
  rcases hv1.eq_or_lt with rfl | hv1
  · by_cases h : a = b <;> simp [Lw, h]
  have h1 : 0 < 1 - v := by linarith
  have i1 := integral_g_le ha hb h1.le (by linarith : 1 - v ≤ 1) le_rfl
  have i2 := integral_g_le ha hb le_rfl h1.le (by linarith : 1 - v ≤ 1)
  rw [Lw_eq_integral ha hb hv hv1]
  calc _ ≤ (1 - v) / v * ((1 ^ 2 - (1 - v) ^ 2) / 2 * (a - b) + (1 - (1 - v)) * b) +
        v / (1 - v) * (((1 - v) ^ 2 - 0 ^ 2) / 2 * (a - b) + (1 - v - 0) * b) := by gcongr
    _ = _ := by field_simp; ring

theorem Lw_pos {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < Lw v a b := by
  rcases hv.eq_or_lt with rfl | hv
  · by_cases h : a = b <;> simp [Lw, h, ha, hb]
  rcases hv1.eq_or_lt with rfl | hv1
  · by_cases h : a = b <;> simp [Lw, h, hb]
  have h1 : 0 < 1 - v := by linarith
  have pos : ∀ c d : ℝ, c < d → 0 < ∫ t in c..d, g a b t := fun c d hcd =>
    intervalIntegral.intervalIntegral_pos_of_pos ((continuous_g a b).intervalIntegrable _ _)
      (fun t => exp_pos _) hcd
  have := pos (1 - v) 1 (by linarith)
  have := pos 0 (1 - v) h1
  rw [Lw_eq_integral ha hb hv hv1]
  positivity

/-- The logarithmic mean increases with both numbers. -/
theorem L_mono {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ a') (h2 : b ≤ b') :
    L a b ≤ L a' b' := by
  rw [L_eq_integral ha hb, L_eq_integral (ha.trans_le h1) (hb.trans_le h2)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_g a b).intervalIntegrable _ _) ((continuous_g a' b').intervalIntegrable _ _)
    (fun t ht => ?_)
  have e1 := log_le_log ha h1
  have e2 := log_le_log hb h2
  unfold g
  apply exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left e1 ht.1,
    mul_le_mul_of_nonneg_left e2 (by linarith [ht.2] : 0 ≤ 1 - t)]

/-- The sharper form of the first inequality in (24). -/
theorem sharper24 {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    L a b ≤ L (Lw v a b) (Lw (1 - v) a b) ∧
      L (Lw v a b) (Lw (1 - v) a b) ≤ (Lw v a b + Lw (1 - v) a b) / 2 :=
  ⟨conjecture36 ha hb hv hv1,
    L_le_A (Lw_pos ha hb hv hv1) (Lw_pos ha hb (by linarith) (by linarith))⟩

/-- The sharper form of the first inequality in (25). -/
theorem sharper25 {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    L a b ≤ L (Lw v a b) (Lw (1 - v) a b) ∧
      L (Lw v a b) (Lw (1 - v) a b) ≤ L ((1 - v) * a + v * b) (v * a + (1 - v) * b) := by
  refine ⟨conjecture36 ha hb hv hv1, L_mono (Lw_pos ha hb hv hv1)
    (Lw_pos ha hb (by linarith) (by linarith)) (Lw_le_Aw ha hb hv hv1) ?_⟩
  have := Lw_le_Aw ha hb (by linarith : 0 ≤ 1 - v) (by linarith)
  rwa [sub_sub_cancel] at this

/-- The value `a` at `v = 0` in the definition is the limit of formula (5). -/
theorem Lw_tendsto_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun v => Lw v a b) (𝓝[>] 0) (𝓝 a) := by
  by_cases h : a = b
  · subst h; simp [Lw]
  have hl := log_sub_ne ha hb h
  have hd : HasDerivAt (fun v => a - g a b (1 - v)) (a * (log a - log b)) 0 := by
    have h1 := (((((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (log a - log b)).const_add
      (log b)).exp).const_sub a
    refine h1.congr_deriv ?_
    simp [exp_log ha]
    ring
  have h1 := tendsto_div_self (by simp [g_one ha]) hd
  have c1 : Tendsto (fun v : ℝ => 1 - v) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun v : ℝ => 1 - v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun v : ℝ => v / (1 - v) * (g a b (1 - v) - b)) (𝓝[>] 0) (𝓝 0) := by
    have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have := (hv.div c1 one_ne_zero).mul ((((continuous_g a b).tendsto 1).comp c1).sub_const b)
    simpa using this
  have h2 := ((c1.mul h1).add c2).const_mul (1 / (log a - log b))
  have e : 1 / (log a - log b) * (1 * (a * (log a - log b)) + 0) = a := by field_simp; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with v hv
  rw [Lw, if_neg h, if_neg hv.1.ne', if_neg hv.2.ne, ← g_mid ha hb]
  ring

/-- The value `b` at `v = 1` in the definition is the limit of formula (5). -/
theorem Lw_tendsto_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun v => Lw v a b) (𝓝[<] 1) (𝓝 b) := by
  have h : Tendsto (fun v : ℝ => 1 - v) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun v : ℝ => 1 - v := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact sub_pos.2 (Set.mem_Iio.1 hv)
  exact ((Lw_tendsto_zero hb ha).comp h).congr (fun v => Lw_swap v a b)

end NestedLogMean

#print axioms NestedLogMean.conjecture36
#print axioms NestedLogMean.strict
#print axioms NestedLogMean.equality
#print axioms NestedLogMean.sharper24
#print axioms NestedLogMean.sharper25
#print axioms NestedLogMean.L_eq_integral
#print axioms NestedLogMean.Lw_eq_integral
#print axioms NestedLogMean.Lw_tendsto_zero
#print axioms NestedLogMean.Lw_tendsto_one
#print axioms NestedLogMean.L_le_A
#print axioms NestedLogMean.L_mono
#print axioms NestedLogMean.Lw_le_Aw
