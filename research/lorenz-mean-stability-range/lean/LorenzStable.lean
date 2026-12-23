import Mathlib

set_option maxHeartbeats 1000000
open Filter Topology MeasureTheory Set

namespace LorenzMean

/-- `x, y, z` solve the Lorenz system with parameters `sg` = σ, `bt` = β and `r` for all
times `t ≥ 0` (one-sided derivative at `t = 0`). -/
structure IsLorenzSolution (sg bt r : ℝ) (x y z : ℝ → ℝ) : Prop where
  hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (sg * (y t - x t)) (Ici 0) t
  hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (r * x t - y t - x t * z t) (Ici 0) t
  hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (x t * y t - bt * z t) (Ici 0) t

/-- The long-time mean `limsup_{T → ∞} (1/T) ∫₀ᵀ x² z dt`, as an extended real number. -/
noncomputable def meanX2Z (x z : ℝ → ℝ) : EReal :=
  limsup (fun T : ℝ => (((1 / T) * ∫ t in (0 : ℝ)..T, x t ^ 2 * z t : ℝ) : EReal)) atTop

namespace IsLorenzSolution
variable {sg bt r : ℝ} {x y z : ℝ → ℝ}

lemma contx (h : IsLorenzSolution sg bt r x y z) : ContinuousOn x (Ici 0) :=
  fun t ht => (h.hx t ht).continuousWithinAt
lemma conty (h : IsLorenzSolution sg bt r x y z) : ContinuousOn y (Ici 0) :=
  fun t ht => (h.hy t ht).continuousWithinAt
lemma contz (h : IsLorenzSolution sg bt r x y z) : ContinuousOn z (Ici 0) :=
  fun t ht => (h.hz t ht).continuousWithinAt

/-- Solutions are bounded. -/
lemma bounded (h : IsLorenzSolution sg bt r x y z) (hs : 0 < sg) (hb : 0 < bt) (hr : 1 < r) :
    ∃ B : ℝ, ∀ t, 0 ≤ t → |x t| ≤ B ∧ |y t| ≤ B ∧ |z t| ≤ B := by
  obtain ⟨k, hk0, hk1, hk2, hk3⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 2 * sg ∧ k ≤ 2 ∧ k ≤ bt :=
    ⟨min (2 * sg) (min 2 bt), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hr0 : 0 < r := by linarith
  set N : ℝ := 4 * bt * r ^ 2 / k with hN
  have hNk : k * N = 4 * bt * r ^ 2 := by rw [hN]; field_simp
  have hN0 : 0 ≤ N := by positivity
  set W : ℝ → ℝ := fun t => r / sg * x t ^ 2 + y t ^ 2 + (z t - 2 * r) ^ 2 with hW
  set u : ℝ → ℝ := fun t => Real.exp (k * t) * (W t - N) with hu
  have hd : ∀ t, 0 < t → HasDerivAt u (Real.exp (k * t) * k * (W t - N) +
      Real.exp (k * t) * (r / sg * (2 * x t * (sg * (y t - x t)))
        + 2 * y t * (r * x t - y t - x t * z t)
        + 2 * (z t - 2 * r) * (x t * y t - bt * z t))) t := by
    intro t ht
    have n := Ici_mem_nhds ht
    have a := (h.hx t ht.le).hasDerivAt n
    have b := (h.hy t ht.le).hasDerivAt n
    have c := (h.hz t ht.le).hasDerivAt n
    have e : HasDerivAt (fun t : ℝ => Real.exp (k * t)) (Real.exp (k * t) * k) t := by
      simpa using ((hasDerivAt_id t).const_mul k).exp
    have w : HasDerivAt W (r / sg * (2 * x t * (sg * (y t - x t)))
        + 2 * y t * (r * x t - y t - x t * z t)
        + 2 * (z t - 2 * r) * (x t * y t - bt * z t)) t := by
      have := (((a.pow 2).const_mul (r / sg)).add (b.pow 2)).add ((c.sub_const (2 * r)).pow 2)
      refine this.congr_deriv ?_
      simp
    exact e.mul (w.sub_const _)
  have hcont : ContinuousOn u (Ici 0) := by
    have := h.contx; have := h.conty; have := h.contz
    simp only [hu, hW]; fun_prop
  have hanti : AntitoneOn u (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    · intro t ht; rw [interior_Ici] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht; rw [(hd t ht).deriv]
      have e1 : Real.exp (k * t) * k * (W t - N) +
        Real.exp (k * t) * (r / sg * (2 * x t * (sg * (y t - x t)))
        + 2 * y t * (r * x t - y t - x t * z t)
        + 2 * (z t - 2 * r) * (x t * y t - bt * z t)) =
        - (Real.exp (k * t) * ((2 * sg - k) * (r / sg * x t ^ 2) + (2 - k) * y t ^ 2
          + (bt - k) * (z t - 2 * r) ^ 2 + bt * z t ^ 2 + (k * N - 4 * bt * r ^ 2))) := by
        simp only [hW]; field_simp; ring
      rw [e1, neg_nonpos, hNk, sub_self, add_zero]
      have h1 : 0 ≤ 2 * sg - k := by linarith
      have h2 : 0 ≤ 2 - k := by linarith
      have h3 : 0 ≤ bt - k := by linarith
      positivity
  have hWb : ∀ t, 0 ≤ t → W t ≤ N + |W 0 - N| := by
    intro t ht
    have h1 : u t ≤ u 0 := hanti (mem_Ici.2 le_rfl) ht ht
    have h2 : u 0 = W 0 - N := by simp [hu]
    rw [h2] at h1
    by_contra hc
    rw [not_le] at hc
    have h3 : 1 ≤ Real.exp (k * t) := Real.one_le_exp (by positivity)
    have h4 : 0 ≤ |W 0 - N| := abs_nonneg _
    have h5 : W 0 - N ≤ |W 0 - N| := le_abs_self _
    have h6 : W t - N ≤ u t := by simp only [hu]; nlinarith
    linarith
  set M := N + |W 0 - N| with hM
  have hM0 : 0 ≤ M := by positivity
  have hsr : 0 < sg / r := by positivity
  refine ⟨sg / r * M + M + 1 + 2 * r, fun t ht => ?_⟩
  have hw := hWb t ht
  simp only [hW] at hw
  have a1 : 0 ≤ r / sg * x t ^ 2 := by positivity
  have a2 : 0 ≤ y t ^ 2 := sq_nonneg _
  have a3 : 0 ≤ (z t - 2 * r) ^ 2 := sq_nonneg _
  have hp : 0 ≤ sg / r * M := by positivity
  have b1 : x t ^ 2 ≤ sg / r * M := by
    have : x t ^ 2 = sg / r * (r / sg * x t ^ 2) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hsr.le
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (x t - 1), sq_nonneg (x t + 1), sq_nonneg (y t - 1), sq_nonneg (y t + 1),
      sq_nonneg (z t - 2 * r - 1), sq_nonneg (z t - 2 * r + 1)]

/-- An auxiliary function proves the upper bound. -/
theorem mean_le_of_certificate (h : IsLorenzSolution sg bt r x y z) (hs : 0 < sg) (hb : 0 < bt) (hr : 1 < r)
    (V VX VY VZ : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hVc : Continuous fun p : ℝ × ℝ × ℝ => V p.1 p.2.1 p.2.2)
    (hV : ∀ (X Y Z : ℝ → ℝ) (X' Y' Z' t : ℝ), HasDerivAt X X' t → HasDerivAt Y Y' t →
      HasDerivAt Z Z' t → HasDerivAt (fun s => V (X s) (Y s) (Z s))
        (VX (X t) (Y t) (Z t) * X' + VY (X t) (Y t) (Z t) * Y' + VZ (X t) (Y t) (Z t) * Z') t)
    (key : ∀ X Y Z : ℝ, VX X Y Z * (sg * (Y - X)) + VY X Y Z * ((r - 1 + 1) * X - Y - (r - 1) * X * Z)
      + VZ X Y Z * (bt * (X * Y - Z)) ≤ c * (1 - X ^ 2 * Z)) :
    meanX2Z x z ≤ ((bt * (r - 1) ^ 2 : ℝ) : EReal) := by
  have hq : 0 < r - 1 := by linarith
  set q := r - 1 with hqd
  set s := √(bt * q) with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = bt * q := Real.sq_sqrt (by positivity)
  obtain ⟨B, hB⟩ := h.bounded hs hb hr
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  set U : ℝ → ℝ := fun t => V (x t / s) (y t / s) (z t / q) with hU
  -- `U` is bounded below
  obtain ⟨m, hm⟩ : ∃ m, ∀ t, 0 ≤ t → m ≤ U t := by
    have hK : IsCompact (Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-B) B) : Set (ℝ × ℝ × ℝ)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hf : Continuous fun p : ℝ × ℝ × ℝ => V (p.1 / s) (p.2.1 / s) (p.2.2 / q) :=
      hVc.comp (f := fun p : ℝ × ℝ × ℝ => (p.1 / s, p.2.1 / s, p.2.2 / q)) (by fun_prop)
    obtain ⟨m, hm⟩ := (hK.image hf).bddBelow
    refine ⟨m, fun t ht => hm ⟨(x t, y t, z t), ?_, rfl⟩⟩
    obtain ⟨b1, b2, b3⟩ := hB t ht
    exact ⟨abs_le.1 b1, abs_le.1 b2, abs_le.1 b3⟩
  -- the derivative of `U` is at most `c (1 - x² z / (β q²))`
  have hder : ∀ t, 0 < t → ∃ d, HasDerivAt U d t ∧ d ≤ c * (1 - x t ^ 2 * z t / (bt * q ^ 2)) := by
    intro t ht
    have n := Ici_mem_nhds ht
    have a := ((h.hx t ht.le).hasDerivAt n).div_const s
    have b := ((h.hy t ht.le).hasDerivAt n).div_const s
    have e := ((h.hz t ht.le).hasDerivAt n).div_const q
    refine ⟨_, hV _ _ _ _ _ _ t a b e, ?_⟩
    have k := key (x t / s) (y t / s) (z t / q)
    have e1 : sg * (y t - x t) / s = sg * (y t / s - x t / s) := by ring
    have e2 : (r * x t - y t - x t * z t) / s
        = (q + 1) * (x t / s) - y t / s - q * (x t / s) * (z t / q) := by
      have : r = q + 1 := by rw [hqd]; ring
      rw [this]; field_simp
    have e3 : (x t * y t - bt * z t) / q = bt * (x t / s * (y t / s) - z t / q) := by
      have : x t / s * (y t / s) = x t * y t / s ^ 2 := by field_simp
      rw [this, hs2]; field_simp
    have e4 : (x t / s) ^ 2 * (z t / q) = x t ^ 2 * z t / (bt * q ^ 2) := by
      rw [div_pow, hs2]; field_simp
    rw [e1, e2, e3, ← e4]
    exact k
  have hUc : ContinuousOn U (Ici 0) := by
    have := h.contx; have := h.conty; have := h.contz
    exact hVc.comp_continuousOn (f := fun t => (x t / s, y t / s, z t / q)) (by fun_prop)
  have hgc : ContinuousOn (fun t => x t ^ 2 * z t) (Ici 0) := by
    have := h.contx; have := h.contz; fun_prop
  -- integrate
  have hint : ∀ T, 0 < T →
      (1 / T) * ∫ t in (0 : ℝ)..T, x t ^ 2 * z t ≤
        bt * q ^ 2 + (bt * q ^ 2 * ((U 0 - m) / c)) * T⁻¹ := by
    intro T hT
    have sub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
    set g : ℝ → ℝ := fun t => c * (1 - x t ^ 2 * z t / (bt * q ^ 2)) with hg
    have hgcont : ContinuousOn g (Icc 0 T) := by
      have := hgc.mono sub; simp only [hg]; fun_prop
    have i0 : IntervalIntegrable (fun t => x t ^ 2 * z t) volume 0 T :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT.le]; exact hgc.mono sub)
    have h1 : U T - U 0 ≤ ∫ t in (0 : ℝ)..T, g t := by
      choose! d hd1 hd2 using hder
      exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT.le (hUc.mono sub)
        (fun t ht => (hd1 t ht.1).hasDerivWithinAt) hgcont.integrableOn_Icc
        (fun t ht => hd2 t ht.1)
    have h2 : ∫ t in (0 : ℝ)..T, g t
        = c * (T - (∫ t in (0 : ℝ)..T, x t ^ 2 * z t) / (bt * q ^ 2)) := by
      simp only [hg]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp)
        (i0.div_const _), intervalIntegral.integral_div]
      simp
    have h3 := hm T hT.le
    rw [h2] at h1
    set J := ∫ t in (0 : ℝ)..T, x t ^ 2 * z t
    have h4 : J / (bt * q ^ 2) ≤ T + (U 0 - m) / c := by
      have : -((U 0 - m) / c) ≤ T - J / (bt * q ^ 2) := by
        rw [← neg_div, div_le_iff₀ hc]; nlinarith
      linarith
    rw [div_le_iff₀ (by positivity)] at h4
    calc 1 / T * J ≤ 1 / T * ((T + (U 0 - m) / c) * (bt * q ^ 2)) := by gcongr
      _ = _ := by field_simp
  -- pass to the limit
  have hlim : Tendsto (fun T : ℝ => ((bt * q ^ 2 + (bt * q ^ 2 * ((U 0 - m) / c)) * T⁻¹ : ℝ) : EReal))
      atTop (𝓝 ((bt * q ^ 2 : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (bt * q ^ 2 * ((U 0 - m) / c))).const_add (bt * q ^ 2)
    rwa [mul_zero, add_zero] at this
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact EReal.coe_le_coe_iff.2 (hint T hT)

end IsLorenzSolution

/-- The nonzero equilibrium is a solution. -/
lemma equilibrium_isSolution {sg bt r : ℝ} (hb : 0 < bt) (hr : 1 < r) :
    IsLorenzSolution sg bt r (fun _ => √(bt * (r - 1))) (fun _ => √(bt * (r - 1))) (fun _ => r - 1) := by
  have h : √(bt * (r - 1)) * √(bt * (r - 1)) = bt * (r - 1) :=
    Real.mul_self_sqrt (mul_nonneg hb.le (by linarith))
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_; ring
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_; ring
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_; rw [h]; ring

lemma equilibrium_mean {bt r : ℝ} (hb : 0 < bt) (hr : 1 < r) :
    meanX2Z (fun _ => √(bt * (r - 1))) (fun _ => r - 1) = ((bt * (r - 1) ^ 2 : ℝ) : EReal) := by
  have h : √(bt * (r - 1)) ^ 2 = bt * (r - 1) := Real.sq_sqrt (mul_nonneg hb.le (by linarith))
  unfold meanX2Z
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with T hT
  congr 1
  rw [h, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  field_simp

/-- `V0 + c φ²`, where `φ = X² - 1 + (2σ/β)(1 - Z)`. -/
noncomputable def Vc (s b q c X Y Z : ℝ) : ℝ :=
  (X ^ 2 * (q * s + q + 2) / (2 * q * s) + 2 * X * Y / q + Y ^ 2 * s / q + Z ^ 2 * s / b
    - Z * (3 * s + 1) / b) / (s + 1) + c * (X ^ 2 - 1 + 2 * s / b * (1 - Z)) ^ 2
noncomputable def VcX (s b q c X Y Z : ℝ) : ℝ :=
  (X * (q * s + q + 2) / (q * s) + 2 * Y / q) / (s + 1)
    + 4 * c * X * (X ^ 2 - 1 + 2 * s / b * (1 - Z))
noncomputable def VcY (s _b q _c X Y _Z : ℝ) : ℝ := (2 * X / q + 2 * Y * s / q) / (s + 1)
noncomputable def VcZ (s b _q c X _Y Z : ℝ) : ℝ :=
  (2 * Z * s / b - (3 * s + 1) / b) / (s + 1)
    - 4 * c * s / b * (X ^ 2 - 1 + 2 * s / b * (1 - Z))

/-- The certificate identity for the whole family. -/
lemma family {s b q : ℝ} (hs : 0 < s) (hb : 0 < b) (hq : 0 < q) (c X Y Z : ℝ) :
    1 - X ^ 2 * Z - (VcX s b q c X Y Z * (s * (Y - X)) + VcY s b q c X Y Z * ((q + 1) * X - Y - q * X * Z)
      + VcZ s b q c X Y Z * (b * (X * Y - Z))) =
    (1 - (s - 1) * (2 * s - b) / (b * (s + 1))) * (1 - Z) ^ 2
      + ((s - 1) / (s + 1) - 2 * c * (2 * s * (2 * s - b) / b)) * (1 - Z)
          * (X ^ 2 - 1 + 2 * s / b * (1 - Z))
      + 4 * c * s * (X ^ 2 - 1 + 2 * s / b * (1 - Z)) ^ 2 := by
  have : s + 1 ≠ 0 := by positivity
  simp only [VcX, VcY, VcZ]; field_simp; ring

/-- A suitable `c` exists as soon as `σ ≤ β + 1`. -/
lemma exists_cert {s b q : ℝ} (hs : 0 < s) (hb : 0 < b) (hq : 0 < q) (hsb : s ≤ b + 1) :
    ∃ c : ℝ, ∀ X Y Z : ℝ, VcX s b q c X Y Z * (s * (Y - X))
      + VcY s b q c X Y Z * ((q + 1) * X - Y - q * X * Z) + VcZ s b q c X Y Z * (b * (X * Y - Z))
        ≤ 1 * (1 - X ^ 2 * Z) := by
  have hs1 : 0 < s + 1 := by positivity
  set a := (s - 1) / (s + 1) with ha
  set th := (s - 1) * (2 * s - b) / (b * (s + 1)) with hth
  have hth1 : 0 ≤ 1 - th := by
    have : 1 - th = 2 * s * (b + 1 - s) / (b * (s + 1)) := by rw [hth]; field_simp; ring
    rw [this]; have : 0 ≤ b + 1 - s := by linarith
    positivity
  rcases le_total 0 th with h0 | h0
  · refine ⟨a ^ 2 / (4 * s), fun X Y Z => ?_⟩
    have id := family hs hb hq (a ^ 2 / (4 * s)) X Y Z
    rw [← ha, ← hth] at id
    have e1 : 2 * (a ^ 2 / (4 * s)) * (2 * s * (2 * s - b) / b) = a * th := by
      rw [ha, hth]; field_simp; ring
    have e2 : 4 * (a ^ 2 / (4 * s)) * s = a ^ 2 := by field_simp
    rw [e1, e2] at id
    set P := X ^ 2 - 1 + 2 * s / b * (1 - Z)
    have p1 := sq_nonneg (a * P + (1 - th) / 2 * (1 - Z))
    have p2 : 0 ≤ (1 - th) * (3 + th) / 4 * (1 - Z) ^ 2 := by positivity
    nlinarith [p1, p2, id]
  · have hp : 0 < 1 - th := by linarith
    refine ⟨a ^ 2 / (4 * s * (1 - th)), fun X Y Z => ?_⟩
    have id := family hs hb hq (a ^ 2 / (4 * s * (1 - th))) X Y Z
    rw [← ha, ← hth] at id
    have e1 : 2 * (a ^ 2 / (4 * s * (1 - th))) * (2 * s * (2 * s - b) / b) = a * th / (1 - th) := by
      have : a * (2 * s * (2 * s - b) / b) = 2 * s * th := by rw [ha, hth]; field_simp
      calc _ = 2 * a * (a * (2 * s * (2 * s - b) / b)) / (4 * s * (1 - th)) := by ring
        _ = _ := by rw [this]; field_simp; ring
    have e2 : 4 * (a ^ 2 / (4 * s * (1 - th))) * s = a ^ 2 / (1 - th) := by field_simp
    rw [e1, e2] at id
    set P := X ^ 2 - 1 + 2 * s / b * (1 - Z)
    have e3 : (1 - th) * (1 - Z) ^ 2 + (a - a * th / (1 - th)) * (1 - Z) * P + a ^ 2 / (1 - th) * P ^ 2
        = ((a * P + (1 - 2 * th) / 2 * (1 - Z)) ^ 2 + (3 - 4 * th) / 4 * (1 - Z) ^ 2) / (1 - th) := by
      field_simp; ring
    have p1 : 0 ≤ ((a * P + (1 - 2 * th) / 2 * (1 - Z)) ^ 2 + (3 - 4 * th) / 4 * (1 - Z) ^ 2) / (1 - th) := by
      have : 0 ≤ 3 - 4 * th := by linarith
      positivity
    rw [e3] at id
    linarith

/-- **Upper bound** for all `σ, β > 0` with `σ ≤ β + 1` and all `r > 1`. -/
theorem mean_x2z_le {sg bt r : ℝ} (hs : 0 < sg) (hb : 0 < bt) (hsb : sg ≤ bt + 1) (hr : 1 < r)
    {x y z : ℝ → ℝ} (h : IsLorenzSolution sg bt r x y z) :
    meanX2Z x z ≤ ((bt * (r - 1) ^ 2 : ℝ) : EReal) := by
  have hq : 0 < r - 1 := by linarith
  obtain ⟨c, hc⟩ := exists_cert hs hb hq hsb
  refine h.mean_le_of_certificate hs hb hr (Vc sg bt (r - 1) c) (VcX sg bt (r - 1) c)
    (VcY sg bt (r - 1) c) (VcZ sg bt (r - 1) c) 1 one_pos ?_ ?_ hc
  · unfold Vc; fun_prop
  · intro X Y Z X' Y' Z' t hX hY hZ
    have hs1 : sg + 1 ≠ 0 := by positivity
    have d := ((((((((hX.pow 2).mul_const ((r - 1) * sg + (r - 1) + 2)).div_const (2 * (r - 1) * sg)).add
      (((hX.const_mul 2).mul hY).div_const (r - 1))).add (((hY.pow 2).mul_const sg).div_const (r - 1))).add
      (((hZ.pow 2).mul_const sg).div_const bt)).sub ((hZ.mul_const (3 * sg + 1)).div_const bt)).div_const
      (sg + 1)).add ((((((hX.pow 2).sub_const 1).add ((hZ.const_sub 1).const_mul (2 * sg / bt))).pow 2)).const_mul c)
    refine d.congr_deriv ?_
    simp only [VcX, VcY, VcZ, Pi.pow_apply, Pi.add_apply]
    have hq0 : r - 1 ≠ 0 := hq.ne'
    generalize r - 1 = q at hq0 ⊢
    push_cast
    field_simp
    ring

/-- **Main theorem.** If `σ, β > 0`, `σ ≤ β + 1` and `r > 1`, then `β (r-1)²` is the greatest
long-time mean of `x² z` over all solutions of the Lorenz system. -/
theorem isGreatest_mean_x2z {sg bt r : ℝ} (hs : 0 < sg) (hb : 0 < bt) (hsb : sg ≤ bt + 1) (hr : 1 < r) :
    IsGreatest {m : EReal | ∃ x y z : ℝ → ℝ, IsLorenzSolution sg bt r x y z ∧ m = meanX2Z x z}
      ((bt * (r - 1) ^ 2 : ℝ) : EReal) := by
  refine ⟨⟨_, _, _, equilibrium_isSolution hb hr, (equilibrium_mean hb hr).symm⟩, ?_⟩
  rintro m ⟨x, y, z, h, rfl⟩
  exact mean_x2z_le hs hb hsb hr h

end LorenzMean

#print axioms LorenzMean.isGreatest_mean_x2z
