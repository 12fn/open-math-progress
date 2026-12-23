import Mathlib

/-!
# The share of information carried by silence

`ρ` is the probability of a spike, `Q1`, `Q0` the stimulus laws given a spike and given silence,
`P = ρ Q1 + (1-ρ) Q0`. The silence term is `(1-ρ) D(Q0‖P)`, the spike term `ρ D(Q1‖P)`.
The conjecture of Williamson, Sahani and Pillow (2015) says that the silence share is at least `ρ/2`.
We prove `1 + ρ / log (1-ρ) < share < (1-ρ) / (-log ρ)`, that both constants are best possible for
binary stimuli, and `ρ/2 < 1 + ρ / log (1-ρ)`.
-/

open Real Set InformationTheory

namespace Silence

/-- The best lower constant. -/
noncomputable def lo (ρ : ℝ) : ℝ := 1 + ρ / log (1 - ρ)

/-- The best upper constant. -/
noncomputable def hi (ρ : ℝ) : ℝ := (1 - ρ) / (-log ρ)

variable {ρ : ℝ}

lemma lt_neg_log (h0 : 0 < ρ) (h1 : ρ < 1) : ρ < -log (1 - ρ) := by
  have := Real.log_lt_sub_one_of_pos (x := 1 - ρ) (by linarith) (by linarith)
  linarith

lemma neg_log_mul_lt (h0 : 0 < ρ) (h1 : ρ < 1) : -log (1 - ρ) * (1 - ρ) < ρ := by
  have h : 0 < 1 - ρ := by linarith
  have := Real.log_lt_sub_one_of_pos (x := (1 - ρ)⁻¹) (by positivity)
    (by intro e; have := mul_inv_cancel₀ h.ne'; rw [e] at this; linarith)
  rw [Real.log_inv] at this
  calc -log (1 - ρ) * (1 - ρ) < ((1 - ρ)⁻¹ - 1) * (1 - ρ) := by gcongr
    _ = ρ := by field_simp; ring

lemma lo_eq (ρ : ℝ) : lo ρ = 1 - ρ / -log (1 - ρ) := by
  unfold lo; rw [div_neg]; ring

lemma lo_pos (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < lo ρ := by
  have := lt_neg_log h0 h1
  rw [lo_eq ρ, sub_pos, div_lt_one (by linarith)]; exact this

lemma lo_lt (h0 : 0 < ρ) (h1 : ρ < 1) : lo ρ < ρ := by
  have h := lt_neg_log h0 h1
  have h' := neg_log_mul_lt h0 h1
  have : 1 - ρ < ρ / -log (1 - ρ) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  rw [lo_eq ρ]; linarith

lemma hi_eq (ρ : ℝ) : hi ρ = 1 - lo (1 - ρ) := by
  unfold hi lo; rw [sub_sub_cancel, div_neg]; ring

lemma lt_hi (h0 : 0 < ρ) (h1 : ρ < 1) : ρ < hi ρ := by
  have := lo_lt (ρ := 1 - ρ) (by linarith) (by linarith)
  rw [hi_eq]; linarith

/-- The conjectured constant is smaller than the best one. -/
theorem half_lt_lo (h0 : 0 < ρ) (h1 : ρ < 1) : ρ / 2 < lo ρ := by
  -- `-log (1-ρ) = 2 artanh x > 2 x` with `x = ρ / (2-ρ)`
  have hL := lt_neg_log h0 h1
  set x := ρ / (2 - ρ) with hx
  have hx0 : 0 < x := by apply div_pos h0; linarith
  have hx1 : x < 1 := by rw [hx, div_lt_one] <;> linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_pos hx0]; exact hx1)
  have e : log (1 + x) - log (1 - x) = -log (1 - ρ) := by
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_inv]
    congr 1
    have : (2 - ρ) ≠ 0 := by linarith
    have : (1 - ρ) ≠ 0 := by linarith
    have h3 : 1 - x = 2 * (1 - ρ) / (2 - ρ) := by rw [hx]; field_simp; ring
    have h4 : 1 + x = 2 / (2 - ρ) := by rw [hx]; field_simp; ring
    rw [h3, h4]; field_simp
  rw [e] at hs
  have hlt : 2 * x < -log (1 - ρ) := by
    have := sum_le_hasSum (Finset.range 2) (fun j _ => by positivity) hs
    have h3 : 0 < x ^ 3 := by positivity
    norm_num [Finset.sum_range_succ] at this
    linarith
  have h2 : 2 * ρ < -log (1 - ρ) * (2 - ρ) := by
    have : 2 * x = 2 * ρ / (2 - ρ) := by rw [hx]; ring
    rw [this, div_lt_iff₀ (by linarith)] at hlt; exact hlt
  have : ρ / -log (1 - ρ) < 1 - ρ / 2 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  rw [lo_eq ρ]; linarith

/-! ### One-variable inequality -/

/-- `ρ · (silence density) - (L-ρ) · (spike density)`, as a function of `f = P(spike | s)`. -/
noncomputable def H (ρ f : ℝ) : ℝ :=
  ρ * ((1 - f) * log (1 - f) - (1 - f) * log (1 - ρ) + f - ρ)
    - (-log (1 - ρ) - ρ) * (f * log f - f * log ρ - f + ρ)

noncomputable def H' (ρ f : ℝ) : ℝ :=
  ρ * (-log (1 - f) + log (1 - ρ)) - (-log (1 - ρ) - ρ) * (log f - log ρ)

lemma H_cont (ρ : ℝ) : Continuous (H ρ) := by
  have h1 : Continuous fun f : ℝ => f * log f := Real.continuous_mul_log
  have h2 : Continuous fun f : ℝ => (1 - f) * log (1 - f) := h1.comp (by fun_prop)
  unfold H; fun_prop

lemma H_deriv (ρ : ℝ) {f : ℝ} (h0 : 0 < f) (h1 : f < 1) : HasDerivAt (H ρ) (H' ρ f) f := by
  have a := Real.hasDerivAt_mul_log h0.ne'
  have b : HasDerivAt (fun f : ℝ => 1 - f) (-1) f := by
    simpa using (hasDerivAt_id f).const_sub 1
  have c := (Real.hasDerivAt_mul_log (x := 1 - f) (by linarith)).comp f b
  have i := hasDerivAt_id f
  have := (((c.sub (b.mul_const (log (1 - ρ)))).add i).sub_const ρ |>.const_mul ρ).sub
    ((((a.sub (i.mul_const (log ρ))).sub i).add_const ρ).const_mul (-log (1 - ρ) - ρ))
  refine this.congr_deriv ?_
  unfold H'; ring

lemma H'_deriv (ρ : ℝ) {f : ℝ} (h0 : 0 < f) (h1 : f < 1) :
    HasDerivAt (H' ρ) (ρ / (1 - f) - (-log (1 - ρ) - ρ) / f) f := by
  have a := Real.hasDerivAt_log h0.ne'
  have b : HasDerivAt (fun f : ℝ => 1 - f) (-1) f := by
    simpa using (hasDerivAt_id f).const_sub 1
  have c := (Real.hasDerivAt_log (x := 1 - f) (by linarith)).comp f b
  have := ((c.neg.add_const (log (1 - ρ))).const_mul ρ).sub
    ((a.sub_const (log ρ)).const_mul (-log (1 - ρ) - ρ))
  refine this.congr_deriv ?_
  ring

lemma H_deriv2 (ρ : ℝ) {f : ℝ} (h0 : 0 < f) (h1 : f < 1) :
    deriv^[2] (H ρ) f = ρ / (1 - f) - (-log (1 - ρ) - ρ) / f := by
  have e : deriv (H ρ) =ᶠ[nhds f] H' ρ := by
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx using (H_deriv ρ hx.1 hx.2).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [e.deriv_eq, (H'_deriv ρ h0 h1).deriv]

lemma H_zero (ρ : ℝ) : H ρ 0 = 0 := by unfold H; simp; ring

lemma H_self (ρ : ℝ) : H ρ ρ = 0 := by unfold H; ring

lemma H'_self (ρ : ℝ) : H' ρ ρ = 0 := by unfold H'; ring

/-- The one-variable inequality, with its equality cases `f = 0` and `f = ρ`. -/
theorem H_pos (h0 : 0 < ρ) (h1 : ρ < 1) {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) (hne : f ≠ ρ) :
    0 < H ρ f := by
  have hL := lt_neg_log h0 h1
  have hc0 := lo_pos h0 h1
  have hc1 := lo_lt h0 h1
  have hcL : -log (1 - ρ) * lo ρ = -log (1 - ρ) - ρ := by
    have : log (1 - ρ) ≠ 0 := by linarith
    unfold lo; field_simp; ring
  have convex : StrictConvexOn ℝ (Icc (lo ρ) 1) (H ρ) := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc _ _) (H_cont ρ).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have x0 : 0 < x := hc0.trans hx.1
    have x1 : 0 < 1 - x := by linarith [hx.2]
    rw [H_deriv2 ρ x0 hx.2, sub_pos, div_lt_div_iff₀ x0 x1]
    have := mul_lt_mul_of_pos_left hx.1 (h0.trans hL)
    nlinarith
  have concave : StrictConcaveOn ℝ (Icc 0 (lo ρ)) (H ρ) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (H_cont ρ).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have x1 : 0 < 1 - x := by linarith [hx.2]
    rw [H_deriv2 ρ hx.1 (by linarith), sub_neg, div_lt_div_iff₀ x1 hx.1]
    have := mul_lt_mul_of_pos_left hx.2 (h0.trans hL)
    nlinarith
  have hd : HasDerivAt (H ρ) 0 ρ := by simpa [H'_self] using H_deriv ρ h0 h1
  have hρ : ρ ∈ Icc (lo ρ) 1 := ⟨hc1.le, h1.le⟩
  have right : ∀ x ∈ Icc (lo ρ) 1, x ≠ ρ → 0 < H ρ x := by
    intro x hx hxne
    rcases lt_or_gt_of_ne hxne with h | h
    · have := convex.slope_lt_of_hasDerivAt hx hρ h hd
      rw [slope_def_field, H_self, div_neg_iff] at this
      rcases this with ⟨_, h'⟩ | ⟨h', _⟩ <;> linarith
    · have := convex.lt_slope_of_hasDerivAt hρ hx h hd
      rw [slope_def_field, H_self, div_pos_iff] at this
      rcases this with ⟨h', _⟩ | ⟨_, h'⟩ <;> linarith
  rcases le_total (lo ρ) f with h | h
  · exact right f ⟨h, hf1⟩ hne
  · have hcpos := right (lo ρ) ⟨le_rfl, by linarith⟩ hc1.ne
    rcases h.eq_or_lt with rfl | h
    · exact hcpos
    have t0 : 0 < f / lo ρ := by positivity
    have t1 : f / lo ρ < 1 := by rwa [div_lt_one hc0]
    have := concave.2 (left_mem_Icc.2 hc0.le) (right_mem_Icc.2 hc0.le) hc0.ne
      (sub_pos.2 t1) t0 (sub_add_cancel 1 (f / lo ρ))
    simp only [smul_eq_mul, H_zero, mul_zero, zero_add, div_mul_cancel₀ f hc0.ne'] at this
    exact (mul_pos t0 hcpos).trans this

/-- The one-variable inequality in terms of the two densities `x = dQ1/dP`, `y = dQ0/dP`. -/
theorem density_pos (h0 : 0 < ρ) (h1 : ρ < 1) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hxy : ρ * x + (1 - ρ) * y = 1) (hne : x ≠ 1) :
    lo ρ * (ρ * klFun x + (1 - ρ) * klFun y) < (1 - ρ) * klFun y := by
  have hL := lt_neg_log h0 h1
  have h1' : 0 < 1 - ρ := by linarith
  have hy' : 1 - ρ * x = (1 - ρ) * y := by linarith
  have key := H_pos h0 h1 (f := ρ * x) (by positivity)
    (by nlinarith [mul_nonneg h1'.le hy]) (by intro e; exact hne (by field_simp at e; exact e))
  have e1 : ρ * x * log (ρ * x) - ρ * x * log ρ - ρ * x + ρ = ρ * klFun x := by
    rw [Real.log_mul h0.ne' hx.ne', klFun_apply]; ring
  have e2 : (1 - ρ * x) * log (1 - ρ * x) - (1 - ρ * x) * log (1 - ρ) + ρ * x - ρ
      = (1 - ρ) * klFun y := by
    rw [klFun_apply]
    rcases hy.eq_or_lt with rfl | hy
    · rw [hy']; simp; linarith
    · rw [hy', Real.log_mul h1'.ne' hy.ne']; linear_combination hxy
  unfold H at key
  rw [e1, e2] at key
  have : lo ρ = 1 - ρ / -log (1 - ρ) := lo_eq ρ
  have hLpos : 0 < -log (1 - ρ) := h0.trans hL
  rw [this]
  have k2 : 0 < (ρ * ((1 - ρ) * klFun y) - (-log (1 - ρ) - ρ) * (ρ * klFun x)) / -log (1 - ρ) :=
    div_pos key hLpos
  have k3 : (ρ * ((1 - ρ) * klFun y) - (-log (1 - ρ) - ρ) * (ρ * klFun x)) / -log (1 - ρ)
      = (1 - ρ) * klFun y
        - (1 - ρ / -log (1 - ρ)) * (ρ * klFun x + (1 - ρ) * klFun y) := by
    generalize -log (1 - ρ) = L at hLpos
    field_simp; ring
  linarith

theorem density_nonneg (h0 : 0 < ρ) (h1 : ρ < 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : ρ * x + (1 - ρ) * y = 1) :
    lo ρ * (ρ * klFun x + (1 - ρ) * klFun y) ≤ (1 - ρ) * klFun y := by
  have h1' : (1 - ρ) ≠ 0 := by linarith
  rcases hx.eq_or_lt with rfl | hx
  · have hy2 : y = (1 - ρ)⁻¹ := by field_simp; linarith
    have hL : log (1 - ρ) ≠ 0 := by linarith [lt_neg_log h0 h1]
    rw [hy2, klFun_zero, klFun_apply, Real.log_inv]
    unfold lo
    apply le_of_eq; field_simp; ring
  · by_cases hne : x = 1
    · subst hne
      have : y = 1 := by
        have : (1 - ρ) * (y - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h h1'
        · linarith
      simp [this, klFun_one]
    · exact (density_pos h0 h1 hx hy hxy hne).le

/-! ### Finite stimulus sets -/

section Finite

variable {ι : Type*} [Fintype ι]

/-- Kullback-Leibler divergence of finite vectors, from the definition (`0 log 0 = 0`). -/
noncomputable def KL (Q P : ι → ℝ) : ℝ := ∑ i, Q i * log (Q i / P i)

/-- The stimulus law `P = ρ Q1 + (1-ρ) Q0`. -/
def mix (ρ : ℝ) (Q0 Q1 : ι → ℝ) (i : ι) : ℝ := ρ * Q1 i + (1 - ρ) * Q0 i

/-- Information carried by silence, `(1-ρ) D(Q0‖P)`. -/
noncomputable def silence (ρ : ℝ) (Q0 Q1 : ι → ℝ) : ℝ := (1 - ρ) * KL Q0 (mix ρ Q0 Q1)

/-- Information carried by spikes, `ρ D(Q1‖P)`. -/
noncomputable def spike (ρ : ℝ) (Q0 Q1 : ι → ℝ) : ℝ := ρ * KL Q1 (mix ρ Q0 Q1)

/-- The share of the total information carried by silence. -/
noncomputable def share (ρ : ℝ) (Q0 Q1 : ι → ℝ) : ℝ :=
  silence ρ Q0 Q1 / (silence ρ Q0 Q1 + spike ρ Q0 Q1)

/-- Probability vectors. -/
def IsProb (Q : ι → ℝ) : Prop := (∀ i, 0 ≤ Q i) ∧ ∑ i, Q i = 1

lemma KL_eq {Q P : ι → ℝ} (hz : ∀ i, P i = 0 → Q i = 0) (hs : ∑ i, Q i = ∑ i, P i) :
    KL Q P = ∑ i, P i * klFun (Q i / P i) := by
  have : ∀ i, P i * klFun (Q i / P i) = Q i * log (Q i / P i) + (P i - Q i) := by
    intro i
    by_cases h : P i = 0
    · simp [h, hz i h]
    · rw [klFun_apply]; field_simp; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, KL]
  ring

lemma silence_pos_aux {Q0 Q1 : ι → ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (p0 : IsProb Q0) (p1 : IsProb Q1)
    (hne : Q0 ≠ Q1) :
    lo ρ * (silence ρ Q0 Q1 + spike ρ Q0 Q1) < silence ρ Q0 Q1 := by
  have h1' : 0 < 1 - ρ := by linarith
  set P := mix ρ Q0 Q1 with hP
  have a : ∀ i, 0 ≤ ρ * Q1 i := fun i => mul_nonneg h0.le (p1.1 i)
  have b : ∀ i, 0 ≤ (1 - ρ) * Q0 i := fun i => mul_nonneg h1'.le (p0.1 i)
  have P0 : ∀ i, 0 ≤ P i := fun i => add_nonneg (a i) (b i)
  have z1 : ∀ i, P i = 0 → Q1 i = 0 := fun i h => by
    have := ((add_eq_zero_iff_of_nonneg (a i) (b i)).1 h).1
    exact (mul_eq_zero.1 this).resolve_left h0.ne'
  have z0 : ∀ i, P i = 0 → Q0 i = 0 := fun i h => by
    have := ((add_eq_zero_iff_of_nonneg (a i) (b i)).1 h).2
    exact (mul_eq_zero.1 this).resolve_left h1'.ne'
  have sP : ∑ i, P i = 1 := by
    simp only [hP, mix, Finset.sum_add_distrib, ← Finset.mul_sum, p0.2, p1.2]; ring
  have dens : ∀ i, 0 < P i → ρ * (Q1 i / P i) + (1 - ρ) * (Q0 i / P i) = 1 := fun i h => by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]; exact div_self h.ne'
  -- some stimulus is over-represented among spikes
  obtain ⟨j, hj⟩ : ∃ j, P j < Q1 j := by
    by_contra hcon
    push Not at hcon
    have e := (Finset.sum_eq_sum_iff_of_le (fun i _ => hcon i)).1 (p1.2.trans sP.symm)
    refine hne (funext fun i => ?_)
    have := e i (Finset.mem_univ i)
    simp only [hP, mix] at this
    have : (1 - ρ) * (Q0 i - Q1 i) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have Pj : 0 < P j := by
    rcases (P0 j).eq_or_lt with h | h
    · rw [z1 j h.symm, ← h] at hj; exact absurd hj (lt_irrefl _)
    · exact h
  rw [silence, spike, ← hP, KL_eq z0 (p0.2.trans sP.symm), KL_eq z1 (p1.2.trans sP.symm)]
  have : ∑ i, P i * (lo ρ * (ρ * klFun (Q1 i / P i) + (1 - ρ) * klFun (Q0 i / P i)))
      < ∑ i, P i * ((1 - ρ) * klFun (Q0 i / P i)) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · rcases (P0 i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (density_nonneg h0 h1 (div_nonneg (p1.1 i) h.le)
          (div_nonneg (p0.1 i) h.le) (dens i h)) h.le
    · exact mul_lt_mul_of_pos_left (density_pos h0 h1 (div_pos (Pj.trans hj) Pj)
        (div_nonneg (p0.1 j) Pj.le) (dens j Pj) ((one_lt_div Pj).2 hj).ne') Pj
  convert this using 1
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
lemma mix_swap (ρ : ℝ) (Q0 Q1 : ι → ℝ) : mix (1 - ρ) Q1 Q0 = mix ρ Q0 Q1 := by
  funext i; simp only [mix]; ring

lemma silence_swap (ρ : ℝ) (Q0 Q1 : ι → ℝ) : silence (1 - ρ) Q1 Q0 = spike ρ Q0 Q1 := by
  rw [silence, spike, mix_swap, sub_sub_cancel]

lemma spike_swap (ρ : ℝ) (Q0 Q1 : ι → ℝ) : spike (1 - ρ) Q1 Q0 = silence ρ Q0 Q1 := by
  rw [silence, spike, mix_swap]

/-- **Main theorem, finite stimulus sets.** If `Q0 ≠ Q1` the total information is positive and the
silence share lies strictly between the two constants. -/
theorem share_bounds {Q0 Q1 : ι → ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (p0 : IsProb Q0) (p1 : IsProb Q1)
    (hne : Q0 ≠ Q1) :
    0 < silence ρ Q0 Q1 + spike ρ Q0 Q1 ∧
      1 + ρ / log (1 - ρ) < share ρ Q0 Q1 ∧ share ρ Q0 Q1 < (1 - ρ) / (-log ρ) := by
  have a := silence_pos_aux h0 h1 p0 p1 hne
  have b := silence_pos_aux (ρ := 1 - ρ) (by linarith) (by linarith) p1 p0 hne.symm
  rw [silence_swap, spike_swap, add_comm (spike ρ Q0 Q1)] at b
  have c : lo ρ < 1 - lo (1 - ρ) := by rw [← hi_eq]; exact (lo_lt h0 h1).trans (lt_hi h0 h1)
  have pos : 0 < silence ρ Q0 Q1 + spike ρ Q0 Q1 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.2 c.le)]
  refine ⟨pos, ?_, ?_⟩
  · change lo ρ < _
    rw [share, lt_div_iff₀ pos]; exact a
  · change _ < hi ρ
    rw [share, div_lt_iff₀ pos, hi_eq]; linarith

/-- **The conjecture** for finite stimulus sets, with strict inequality. -/
theorem half_lt_share {Q0 Q1 : ι → ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (p0 : IsProb Q0)
    (p1 : IsProb Q1) (hne : Q0 ≠ Q1) : ρ / 2 < share ρ Q0 Q1 :=
  (half_lt_lo h0 h1).trans (share_bounds h0 h1 p0 p1 hne).2.1

end Finite

/-! ### Sharpness, already for binary stimuli -/

lemma isProb_pair {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1) : IsProb ![δ, 1 - δ] := by
  constructor
  · intro i; fin_cases i <;> simp <;> linarith
  · simp

/-- One stimulus never elicits a spike and has probability `(1-ρ) δ`: the share is within `δ` of
the lower constant. -/
theorem share_near_lo (h0 : 0 < ρ) (h1 : ρ < 1) {δ : ℝ} (d0 : 0 < δ) (d1 : δ < 1) :
    share ρ ![δ, 1 - δ] ![0, 1] ≤ 1 + ρ / log (1 - ρ) + δ := by
  have h1' : 0 < 1 - ρ := by linarith
  have d1' : 0 < 1 - δ := by linarith
  have hL := lt_neg_log h0 h1
  have hne : (![δ, 1 - δ] : Fin 2 → ℝ) ≠ ![0, 1] := fun e => d0.ne' (by simpa using congrFun e 0)
  have pos := (share_bounds h0 h1 (isProb_pair d0.le d1.le)
    (by simpa using isProb_pair (δ := 0) le_rfl zero_le_one) hne).1
  rw [share, div_le_iff₀ pos]
  set u := 1 - (1 - ρ) * δ with hu
  have uρ : ρ ≤ u := by rw [hu]; nlinarith
  have u0 : 0 < u := h0.trans_le uρ
  set A := log ((1 - δ) / u) with hA
  have eS : silence ρ ![δ, 1 - δ] ![0, 1] = (1 - ρ) * (δ * -log (1 - ρ) + (1 - δ) * A) := by
    have e1 : δ / ((1 - ρ) * δ) = (1 - ρ)⁻¹ := by field_simp
    have e2 : ρ + (1 - ρ) * (1 - δ) = u := by rw [hu]; ring
    simp [silence, KL, mix, Fin.sum_univ_two, e1, e2, hA]
  have eT : spike ρ ![δ, 1 - δ] ![0, 1] = ρ * -log u := by
    have e2 : ρ + (1 - ρ) * (1 - δ) = u := by rw [hu]; ring
    simp [spike, KL, mix, Fin.sum_univ_two, e2]
  have A1 : A ≤ (1 - δ) / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have A2 : 1 - u / (1 - δ) ≤ A := by
    have := Real.one_sub_inv_le_log_of_pos (x := (1 - δ) / u) (by positivity)
    rwa [inv_div] at this
  have T1 : 1 - u ≤ -log u := by linarith [Real.log_le_sub_one_of_pos u0]
  have A2' : -(ρ * δ) ≤ (1 - δ) * A := by
    have := mul_le_mul_of_nonneg_left A2 d1'.le
    have e : (1 - δ) * (1 - u / (1 - δ)) = -(ρ * δ) := by rw [hu]; field_simp; ring
    linarith
  have A1' : (1 - δ) * A ≤ -(ρ * δ) + ρ * δ * δ := by
    have := mul_le_mul_of_nonneg_left A1 d1'.le
    have e : (1 - δ) * ((1 - δ) / u - 1) = -(ρ * δ) + ρ * δ * (ρ * δ / u) := by
      have h : 1 - δ = u - ρ * δ := by rw [hu]; ring
      rw [h]; field_simp; ring
    have e' : ρ * δ / u ≤ δ := by rw [div_le_iff₀ u0]; nlinarith
    have := mul_le_mul_of_nonneg_left e' (mul_pos h0 d0).le
    linarith
  have tot : (1 - ρ) * δ * -log (1 - ρ) ≤
      silence ρ ![δ, 1 - δ] ![0, 1] + spike ρ ![δ, 1 - δ] ![0, 1] := by
    rw [eS, eT]
    have k1 := mul_le_mul_of_nonneg_left A2' h1'.le
    have k2 := mul_le_mul_of_nonneg_left T1 h0.le
    rw [hu] at k2 ⊢
    linarith
  have c0 : 0 < lo ρ + δ := add_pos (lo_pos h0 h1) d0
  have hcL : -log (1 - ρ) * lo ρ = -log (1 - ρ) - ρ := by
    have : log (1 - ρ) ≠ 0 := by linarith
    unfold lo; field_simp; ring
  change _ ≤ (lo ρ + δ) * _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left tot c0.le)
  have r : (lo ρ + δ) * ((1 - ρ) * δ * -log (1 - ρ))
      = (1 - ρ) * (δ * -log (1 - ρ) - ρ * δ + δ * δ * -log (1 - ρ)) := by
    linear_combination (1 - ρ) * δ * hcL
  rw [r, eS]
  refine mul_le_mul_of_nonneg_left ?_ h1'.le
  have := mul_le_mul_of_nonneg_left hL.le (mul_pos d0 d0).le
  linarith

/-- The lower constant cannot be raised, for any `ρ`, even for binary stimuli. -/
theorem lower_sharp (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ Q0 Q1 : Fin 2 → ℝ, IsProb Q0 ∧ IsProb Q1 ∧ Q0 ≠ Q1 ∧
      share ρ Q0 Q1 < 1 + ρ / log (1 - ρ) + ε := by
  have d0 : 0 < min (ε / 2) (1 / 2) := by positivity
  have d1 : min (ε / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨_, _, isProb_pair d0.le d1.le,
    by simpa using isProb_pair (δ := 0) le_rfl zero_le_one,
    fun e => d0.ne' (by simpa using congrFun e 0), (share_near_lo h0 h1 d0 d1).trans_lt ?_⟩
  linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]

/-- The upper constant cannot be lowered, for any `ρ`, even for binary stimuli. -/
theorem upper_sharp (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ Q0 Q1 : Fin 2 → ℝ, IsProb Q0 ∧ IsProb Q1 ∧ Q0 ≠ Q1 ∧
      (1 - ρ) / (-log ρ) - ε < share ρ Q0 Q1 := by
  obtain ⟨Q1, Q0, p1, p0, hne, h⟩ :=
    lower_sharp (ρ := 1 - ρ) (by linarith) (by linarith) he
  refine ⟨Q0, Q1, p0, p1, hne.symm, ?_⟩
  have pos := (share_bounds h0 h1 p0 p1 hne.symm).1
  change _ < lo (1 - ρ) + ε at h
  have e : share (1 - ρ) Q1 Q0 = 1 - share ρ Q0 Q1 := by
    rw [share, share, silence_swap, spike_swap, add_comm (spike ρ Q0 Q1)]
    field_simp; ring
  change hi ρ - ε < _
  rw [hi_eq]; rw [e] at h; linarith

/-! ### Arbitrary measurable spaces -/

section Measure

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The stimulus law `P = ρ Q1 + (1-ρ) Q0` as a measure. -/
noncomputable def mixM (ρ : ℝ) (Q0 Q1 : Measure Ω) : Measure Ω :=
  ENNReal.ofReal ρ • Q1 + ENNReal.ofReal (1 - ρ) • Q0

lemma ac1 (h0 : 0 < ρ) (Q0 Q1 : Measure Ω) : Q1 ≪ mixM ρ Q0 Q1 := by
  intro s hs
  have : ENNReal.ofReal ρ * Q1 s = 0 := by
    simp only [mixM, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero] at hs
    exact hs.1
  exact (mul_eq_zero.1 this).resolve_left (by simpa using h0)

lemma ac0 (h1 : ρ < 1) (Q0 Q1 : Measure Ω) : Q0 ≪ mixM ρ Q0 Q1 := by
  intro s hs
  have : ENNReal.ofReal (1 - ρ) * Q0 s = 0 := by
    simp only [mixM, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero] at hs
    exact hs.2
  exact (mul_eq_zero.1 this).resolve_left (by simpa using h1)

variable (Q0 Q1 : Measure Ω) [IsProbabilityMeasure Q0] [IsProbabilityMeasure Q1]

lemma mixM_prob (h0 : 0 < ρ) (h1 : ρ < 1) : IsProbabilityMeasure (mixM ρ Q0 Q1) := by
  constructor
  simp only [mixM, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0.le (by linarith)]; simp

lemma dens_ae (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∀ᵐ ω ∂(mixM ρ Q0 Q1), ρ * (Q1.rnDeriv (mixM ρ Q0 Q1) ω).toReal
      + (1 - ρ) * (Q0.rnDeriv (mixM ρ Q0 Q1) ω).toReal = 1 := by
  have := mixM_prob Q0 Q1 h0 h1
  have i1 : IsFiniteMeasure (ENNReal.ofReal ρ • Q1) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have i0 : IsFiniteMeasure (ENNReal.ofReal (1 - ρ) • Q0) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have s := Measure.rnDeriv_self (mixM ρ Q0 Q1)
  have a := Measure.rnDeriv_add (ENNReal.ofReal ρ • Q1) (ENNReal.ofReal (1 - ρ) • Q0)
    (mixM ρ Q0 Q1)
  have b1 := Measure.rnDeriv_smul_left_of_ne_top Q1 (mixM ρ Q0 Q1) (r := ENNReal.ofReal ρ)
    ENNReal.ofReal_ne_top
  have b0 := Measure.rnDeriv_smul_left_of_ne_top Q0 (mixM ρ Q0 Q1) (r := ENNReal.ofReal (1 - ρ))
    ENNReal.ofReal_ne_top
  have t1 := Measure.rnDeriv_lt_top Q1 (mixM ρ Q0 Q1)
  have t0 := Measure.rnDeriv_lt_top Q0 (mixM ρ Q0 Q1)
  filter_upwards [s, a, b1, b0, t1, t0] with ω s a b1 b0 t1 t0
  have a' : (mixM ρ Q0 Q1).rnDeriv (mixM ρ Q0 Q1) ω = _ := a
  rw [s, Pi.add_apply, b1, b0, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at a'
  have := congrArg ENNReal.toReal a'
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t1.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t0.ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ρ)] at this
  simpa using this.symm

lemma int_klFun {μ Q : Measure Ω} [IsFiniteMeasure μ] {C : ℝ}
    (h : ∀ᵐ ω ∂μ, (Q.rnDeriv μ ω).toReal ≤ C) :
    Integrable (fun ω => klFun (Q.rnDeriv μ ω).toReal) μ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn
    continuous_klFun.continuousOn
  refine Integrable.of_bound
    (measurable_klFun.comp (Measure.measurable_rnDeriv Q μ).ennreal_toReal).aestronglyMeasurable K ?_
  filter_upwards [h] with ω hω using hK _ ⟨ENNReal.toReal_nonneg, hω⟩

/-- **Main theorem, any measurable space** (lower half): both divergences are finite and the
silence term exceeds `lo ρ` times the total, strictly. -/
theorem measure_lower (h0 : 0 < ρ) (h1 : ρ < 1) (hne : Q0 ≠ Q1) :
    klDiv Q0 (mixM ρ Q0 Q1) ≠ ⊤ ∧ klDiv Q1 (mixM ρ Q0 Q1) ≠ ⊤ ∧
    lo ρ * ((1 - ρ) * (klDiv Q0 (mixM ρ Q0 Q1)).toReal + ρ * (klDiv Q1 (mixM ρ Q0 Q1)).toReal)
      < (1 - ρ) * (klDiv Q0 (mixM ρ Q0 Q1)).toReal := by
  have := mixM_prob Q0 Q1 h0 h1
  have h1' : 0 < 1 - ρ := by linarith
  have a1 := ac1 h0 Q0 Q1
  have a0 := ac0 h1 Q0 Q1
  have D := dens_ae Q0 Q1 h0 h1
  set P := mixM ρ Q0 Q1 with hP
  have i1 : Integrable (fun ω => klFun (Q1.rnDeriv P ω).toReal) P := by
    refine int_klFun (C := ρ⁻¹) ?_
    filter_upwards [D] with ω h
    rw [← one_div, le_div_iff₀ h0]
    have := mul_nonneg h1'.le (ENNReal.toReal_nonneg (a := Q0.rnDeriv P ω)); linarith
  have i0 : Integrable (fun ω => klFun (Q0.rnDeriv P ω).toReal) P := by
    refine int_klFun (C := (1 - ρ)⁻¹) ?_
    filter_upwards [D] with ω h
    rw [← one_div, le_div_iff₀ h1']
    have := mul_nonneg h0.le (ENNReal.toReal_nonneg (a := Q1.rnDeriv P ω)); linarith
  refine ⟨klDiv_ne_top a0 ((integrable_klFun_rnDeriv_iff a0).1 i0),
    klDiv_ne_top a1 ((integrable_klFun_rnDeriv_iff a1).1 i1), ?_⟩
  rw [toReal_klDiv_eq_integral_klFun a0, toReal_klDiv_eq_integral_klFun a1]
  set G : Ω → ℝ := fun ω => (1 - ρ) * klFun (Q0.rnDeriv P ω).toReal
    - lo ρ * ((1 - ρ) * klFun (Q0.rnDeriv P ω).toReal + ρ * klFun (Q1.rnDeriv P ω).toReal) with hG
  have iS : Integrable (fun ω => (1 - ρ) * klFun (Q0.rnDeriv P ω).toReal
      + ρ * klFun (Q1.rnDeriv P ω).toReal) P := (i0.const_mul _).add (i1.const_mul _)
  have iG : Integrable G P := (i0.const_mul _).sub (iS.const_mul _)
  have G0 : 0 ≤ᵐ[P] G := by
    filter_upwards [D] with ω h
    have := density_nonneg h0 h1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg h
    simp only [hG, Pi.zero_apply]; linarith
  have eG : ∫ ω, G ω ∂P = (1 - ρ) * ∫ ω, klFun (Q0.rnDeriv P ω).toReal ∂P
      - lo ρ * ((1 - ρ) * ∫ ω, klFun (Q0.rnDeriv P ω).toReal ∂P
        + ρ * ∫ ω, klFun (Q1.rnDeriv P ω).toReal ∂P) := by
    simp only [hG]
    rw [integral_sub (i0.const_mul _) (iS.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
  have pos : 0 < ∫ ω, G ω ∂P := by
    refine (integral_nonneg_of_ae G0).lt_of_ne fun hzero => hne ?_
    have gz := (integral_eq_zero_iff_of_nonneg_ae G0 iG).1 hzero.symm
    -- then `dQ1/dP ≤ 1` almost everywhere, hence `= 1`, hence `Q1 = P = Q0`
    have le1 : ∀ᵐ ω ∂P, (Q1.rnDeriv P ω).toReal ≤ 1 := by
      filter_upwards [D, gz] with ω h g
      by_contra hgt
      push Not at hgt
      have := density_pos h0 h1 (zero_lt_one.trans hgt) ENNReal.toReal_nonneg h hgt.ne'
      simp only [hG, Pi.zero_apply] at g; linarith
    have ix : Integrable (fun ω => (Q1.rnDeriv P ω).toReal) P := Measure.integrable_toReal_rnDeriv
    have ex : ∫ ω, (1 - (Q1.rnDeriv P ω).toReal) ∂P = 0 := by
      rw [integral_sub (integrable_const _) ix, Measure.integral_toReal_rnDeriv a1]; simp
    have x1 := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [le1] with ω h using sub_nonneg.2 h) ((integrable_const _).sub ix)).1 ex
    have x1' : Q1.rnDeriv P =ᵐ[P] 1 := by
      filter_upwards [x1] with ω h
      have : (Q1.rnDeriv P ω).toReal = 1 := by
        simp only [Pi.sub_apply, Pi.zero_apply] at h; linarith
      simpa using (ENNReal.toReal_eq_one_iff _).1 this
    have y1' : Q0.rnDeriv P =ᵐ[P] 1 := by
      filter_upwards [x1', D] with ω h d
      rw [h] at d
      have : (Q0.rnDeriv P ω).toReal = 1 := by
        have : (1 - ρ) * ((Q0.rnDeriv P ω).toReal - 1) = 0 := by
          simp only [Pi.one_apply, ENNReal.toReal_one] at d; linarith
        rcases mul_eq_zero.1 this with h | h <;> linarith
      simpa using (ENNReal.toReal_eq_one_iff _).1 this
    rw [← Measure.withDensity_rnDeriv_eq Q0 P a0, ← Measure.withDensity_rnDeriv_eq Q1 P a1,
      withDensity_congr_ae y1', withDensity_congr_ae x1']
  linarith

/-- **Main theorem, any measurable space**: finite positive total, both bounds, and the conjecture. -/
theorem measure_share_bounds (h0 : 0 < ρ) (h1 : ρ < 1) (hne : Q0 ≠ Q1) :
    let P := mixM ρ Q0 Q1
    let S := (1 - ρ) * (klDiv Q0 P).toReal
    let T := ρ * (klDiv Q1 P).toReal
    klDiv Q0 P ≠ ⊤ ∧ klDiv Q1 P ≠ ⊤ ∧ 0 < S + T ∧ ρ / 2 < S / (S + T) ∧
      1 + ρ / log (1 - ρ) < S / (S + T) ∧ S / (S + T) < (1 - ρ) / (-log ρ) := by
  intro P S T
  obtain ⟨f0, f1, a⟩ := measure_lower Q0 Q1 h0 h1 hne
  have b := (measure_lower (ρ := 1 - ρ) Q1 Q0 (by linarith) (by linarith) hne.symm).2.2
  have sw : mixM (1 - ρ) Q1 Q0 = P := by
    simp only [P, mixM, sub_sub_cancel]; rw [add_comm]
  rw [sw, sub_sub_cancel] at b
  change lo ρ * (S + T) < S at a
  change lo (1 - ρ) * (T + S) < T at b
  have c : lo ρ < 1 - lo (1 - ρ) := by rw [← hi_eq]; exact (lo_lt h0 h1).trans (lt_hi h0 h1)
  have pos : 0 < S + T := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.2 c.le)]
  have l : lo ρ < S / (S + T) := by rw [lt_div_iff₀ pos]; exact a
  refine ⟨f0, f1, pos, (half_lt_lo h0 h1).trans l, l, ?_⟩
  change _ < hi ρ
  rw [div_lt_iff₀ pos, hi_eq]; linarith

end Measure

end Silence

#print axioms Silence.share_bounds
#print axioms Silence.half_lt_share
#print axioms Silence.lower_sharp
#print axioms Silence.upper_sharp
#print axioms Silence.measure_share_bounds
