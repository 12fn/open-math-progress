import Mathlib

/-!
# EFGM copulas that are not limits of mixtures of Archimedean copulas

A. Šeliga (Iranian J. Fuzzy Systems 23(6) (2026), 223-238, Open Question 3) asks whether every copula
`u v + θ u v (1 - u) (1 - v)`, `-1 ≤ θ ≤ 1`, lies in the closed convex hull of the associative copulas.

* Section 1: Archimedean copulas, the EFGM family, and the functional `Lam`.
* Sections 2 to 4: `lam_nonneg`, the inequality `Lam h C ≥ 0` for all Archimedean copulas (Theorem 6 of the paper).
* Section 5: `efgm_far`: for `θ < -3/4` the EFGM copula has a positive uniform distance from all finite mixtures of
  Archimedean copulas (Corollary 8 of the paper).

The Archimedean copulas are dense in the associative ones (Klement, Mesiar, Pap; Lemma 7 of the paper). This is not
proved here.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory

namespace CopulaMixtures

/-! ## 1. Definitions -/

/-- `ψ` is convex and continuous on `[0, ∞)` with `ψ 0 = 1` and limit `0`, and `φ` is its inverse on `(0, 1]`:
`φ` is the generator of an Archimedean copula. -/
structure IsGenerator (ψ φ : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Ici 0) ψ
  cont : ContinuousOn ψ (Ici 0)
  zero : ψ 0 = 1
  lim : Tendsto ψ atTop (𝓝 0)
  nonneg : ∀ u, 0 < u → u ≤ 1 → 0 ≤ φ u
  inv : ∀ u, 0 < u → u ≤ 1 → ψ (φ u) = u

/-- `C u v = ψ (φ u + φ v)` on the unit square, and `C = 0` where `u = 0` or `v = 0`. -/
def IsArchimedean (C : ℝ → ℝ → ℝ) : Prop :=
  ∃ ψ φ, IsGenerator ψ φ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
    C u v = if u = 0 ∨ v = 0 then 0 else ψ (φ u + φ v)

/-- The Eyraud-Farlie-Gumbel-Morgenstern family. -/
def efgm (θ u v : ℝ) : ℝ := u * v + θ * u * v * (1 - u) * (1 - v)

/-- The integral of the section `u ↦ C u (1 - h)`. -/
noncomputable def J (C : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, C u (1 - h)

/-- The functional of Theorem 6. -/
noncomputable def Lam (h : ℝ) (C : ℝ → ℝ → ℝ) : ℝ :=
  J C (2 * h) - 2 * J C h + 1 / 2 + (1 + h) * (C (1 - h) (1 - h) - 1 + 2 * h) - h ^ 2 / 2

/-! ## 2. The inverse generator -/

variable {ψ φ : ℝ → ℝ}

lemma IsGenerator.growth (H : IsGenerator ψ φ) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    ψ b + (ψ b - ψ a) / (b - a) * (c - b) ≤ ψ c := by
  have := H.convex.slope_mono_adjacent (mem_Ici.2 ha) (mem_Ici.2 (by linarith : (0 : ℝ) ≤ c)) hab hbc
  rw [le_div_iff₀ (by linarith)] at this
  linarith

lemma IsGenerator.anti (H : IsGenerator ψ φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ψ b ≤ ψ a := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  by_contra hlt
  push Not at hlt
  set m := (ψ b - ψ a) / (b - a) with hm
  have hmpos : 0 < m := div_pos (by linarith) (by linarith)
  have h1 : Tendsto (fun c => ψ b + m * (c - b)) atTop atTop := by
    apply tendsto_atTop_add_const_left
    exact (tendsto_atTop_add_const_right _ (-b) tendsto_id).const_mul_atTop hmpos
  have h2 : Tendsto ψ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_gt_atTop b] with c hc using H.growth ha hab hc
  exact not_tendsto_nhds_of_tendsto_atTop h2 0 H.lim

lemma IsGenerator.psi_nonneg (H : IsGenerator ψ φ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ ψ a := by
  refine le_of_tendsto H.lim ?_
  filter_upwards [eventually_ge_atTop a] with c hc using H.anti ha hc

lemma IsGenerator.strict (H : IsGenerator ψ φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : 0 < ψ b) :
    ψ b < ψ a := by
  by_contra hle
  push Not at hle
  have h0 : 0 ≤ (ψ b - ψ a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have : ψ b ≤ 0 := by
    refine ge_of_tendsto H.lim ?_
    filter_upwards [eventually_gt_atTop b] with c hc
    have h1 := H.growth ha hab hc
    have h2 : 0 ≤ (ψ b - ψ a) / (b - a) * (c - b) := mul_nonneg h0 (by linarith)
    linarith
  linarith

lemma IsGenerator.phi_anti (H : IsGenerator ψ φ) {u w : ℝ} (hu : 0 < u) (huw : u ≤ w) (hw : w ≤ 1) :
    φ w ≤ φ u := by
  by_contra hlt
  push Not at hlt
  have := H.strict (H.nonneg u hu (huw.trans hw)) hlt (by rw [H.inv w (hu.trans_le huw) hw]; linarith)
  rw [H.inv w (hu.trans_le huw) hw, H.inv u hu (huw.trans hw)] at this
  linarith

lemma IsGenerator.phi_psi (H : IsGenerator ψ φ) {t : ℝ} (ht : 0 ≤ t) (hp : 0 < ψ t) : φ (ψ t) = t := by
  have h1 : ψ t ≤ 1 := H.zero ▸ H.anti le_rfl ht
  have h2 := H.inv _ hp h1
  have h3 := H.nonneg _ hp h1
  rcases lt_trichotomy (φ (ψ t)) t with h | h | h
  · have := H.strict h3 h hp; linarith
  · exact h
  · have := H.strict ht h (by rw [h2]; exact hp); linarith

/-- The decrease over an interval of length `s` gets smaller. -/
lemma IsGenerator.shift (H : IsGenerator ψ φ) {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) :
    ψ b - ψ (b + s) ≤ ψ a - ψ (a + s) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have hL : 0 < b + s - a := by linarith
  have hx : a ∈ Ici (0 : ℝ) := ha
  have hz : b + s ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
  have hp : 0 ≤ s / (b + s - a) := by positivity
  have hq : 0 ≤ (b - a) / (b + s - a) := div_nonneg (by linarith) hL.le
  have h1 := H.convex.2 hx hz hp hq (by field_simp; ring)
  have h2 := H.convex.2 hx hz hq hp (by field_simp; ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : s / (b + s - a) * a + (b - a) / (b + s - a) * (b + s) = b := by field_simp; ring
  have e2 : (b - a) / (b + s - a) * a + s / (b + s - a) * (b + s) = a + s := by field_simp; ring
  have e3 : s / (b + s - a) + (b - a) / (b + s - a) = 1 := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have : ψ b + ψ (a + s) ≤ (s / (b + s - a) + (b - a) / (b + s - a)) * (ψ a + ψ (b + s)) := by linarith
  rw [e3] at this
  linarith

/-! ## 3. The sections of the copula -/

/-- `u ↦ ψ (φ u + s)` is nondecreasing and 1-Lipschitz on `(0, 1]`. -/
lemma IsGenerator.section_lip (H : IsGenerator ψ φ) {s : ℝ} (hs : 0 ≤ s) {u w : ℝ} (hu : 0 < u) (huw : u ≤ w)
    (hw : w ≤ 1) : ψ (φ u + s) ≤ ψ (φ w + s) ∧ ψ (φ w + s) - ψ (φ u + s) ≤ w - u := by
  have h1 := H.phi_anti hu huw hw
  have h2 := H.nonneg w (hu.trans_le huw) hw
  have h3 := H.shift h2 h1 hs
  rw [H.inv u hu (huw.trans hw), H.inv w (hu.trans_le huw) hw] at h3
  exact ⟨H.anti (by linarith) (by linarith), by linarith⟩

lemma IsGenerator.section_cont (H : IsGenerator ψ φ) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun u => ψ (φ u + s)) (Ioc 0 1) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro u hu w hw
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total u w with h | h
  · have := H.section_lip hs hu.1 h hw.2
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this.2
  · have := H.section_lip hs hw.1 h hu.2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact this.2

lemma IsGenerator.section_int (H : IsGenerator ψ φ) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun u => ψ (φ u + s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.of_bound ((H.section_cont hs).aestronglyMeasurable measurableSet_Ioc) 1 ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
  have h0 := H.nonneg u hu.1 hu.2
  rw [Real.norm_eq_abs, abs_of_nonneg (H.psi_nonneg (by linarith)), ← H.zero]
  exact H.anti le_rfl (by linarith)

/-! ## 4. The inequality for Archimedean copulas -/

/-- The second difference of the sections. -/
noncomputable def X (ψ φ : ℝ → ℝ) (T u : ℝ) : ℝ := u - 2 * ψ (φ u + T) + ψ (φ u + 2 * T)

lemma IsGenerator.X_cont (H : IsGenerator ψ φ) {T : ℝ} (hT : 0 ≤ T) : ContinuousOn (X ψ φ T) (Ioc 0 1) :=
  (continuousOn_id.sub ((H.section_cont hT).const_smul (2 : ℝ))).add (H.section_cont (by linarith))

lemma IsGenerator.X_int (H : IsGenerator ψ φ) {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable (X ψ φ T) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_id.sub ((H.section_int hT).const_mul 2)).add (H.section_int (by linarith))

lemma IsGenerator.X_nonneg (H : IsGenerator ψ φ) {T u : ℝ} (hT : 0 ≤ T) (hu : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ X ψ φ T u := by
  have h := H.shift (H.nonneg u hu hu1) (by linarith : φ u ≤ φ u + T) hT
  rw [H.inv u hu hu1, show φ u + T + T = φ u + 2 * T by ring] at h
  unfold X
  linarith

/-- Step 2 of the proof, on `[0, N]`. -/
lemma IsGenerator.X_lower (H : IsGenerator ψ φ) {T N : ℝ} (hT : 0 < T) (hN : 0 < N) (hp : 0 < ψ N) :
    ((ψ T - ψ (2 * T)) ^ 2 - ψ N ^ 2) / 2 ≤ ∫ u in ψ N..1, X ψ φ T u := by
  set r : ℝ → ℝ := fun t => derivWithin ψ (Ioi t) t with hr
  set y : ℝ → ℝ := fun t => ψ t - ψ (t + T) with hy
  have hpos : ∀ t ∈ Icc 0 N, 0 < ψ t := fun t ht => hp.trans_le (H.anti ht.1 ht.2)
  have hle1 : ∀ t, 0 ≤ t → ψ t ≤ 1 := fun t ht => H.zero ▸ H.anti le_rfl ht
  have hder : ∀ t, 0 < t → HasDerivWithinAt ψ (r t) (Ioi t) t := fun t ht =>
    H.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by rw [interior_Ici]; exact ht)
  have hslope : ∀ t, 0 < t → y t ≤ T * (-r t) := by
    intro t ht
    have h1 := H.convex.rightDeriv_le_slope (mem_Ici.2 ht.le) (mem_Ici.2 (by linarith : (0 : ℝ) ≤ t + T))
      (by linarith : t < t + T) (hder t ht).differentiableWithinAt
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    simp only [hy, hr]
    linarith
  have hycont : ContinuousOn y (Ici 0) :=
    H.cont.sub (H.cont.comp (by fun_prop) fun t ht => mem_Ici.2 (by linarith [mem_Ici.1 ht]))
  have hy0 : ∀ t, 0 ≤ t → 0 ≤ y t := fun t ht => sub_nonneg.2 (H.anti ht (by linarith))
  have hyanti : ∀ a b, 0 ≤ a → a ≤ b → y b ≤ y a := fun a b ha hab => H.shift ha hab hT.le
  have hXy : ∀ t ∈ Icc 0 N, X ψ φ T (ψ t) = y t - y (t + T) := by
    intro t ht
    simp only [X, hy, H.phi_psi ht.1 (hpos t ht), show t + T + T = t + 2 * T by ring]
    ring
  have hrint : IntegrableOn (fun t => -r t) (Ioc 0 N) := by
    refine intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun t => -ψ t)
      ((H.cont.mono Icc_subset_Ici_self).neg) (fun t ht => (hder t ht.1).neg) ?_
    intro t ht
    have h1 := hslope t ht.1
    have h2 := hy0 t ht.1.le
    by_contra h
    push Not at h
    nlinarith
  have hzcont : ContinuousOn (fun t => y t - y (t + T)) (Icc 0 N) :=
    (hycont.mono Icc_subset_Ici_self).sub
      (hycont.comp (by fun_prop) fun t ht => mem_Ici.2 (by linarith [ht.1]))
  have hsub : (∫ t in (0 : ℝ)..N, (X ψ φ T ∘ ψ) t * r t) = ∫ u in ψ 0..ψ N, X ψ φ T u := by
    have himg : ψ '' Icc 0 N ⊆ Icc (ψ N) 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨H.anti ht.1 ht.2, hle1 t ht.1⟩
    have hIcc : Icc (ψ N) 1 ⊆ Ioc 0 1 := fun u hu => ⟨hp.trans_le hu.1, hu.2⟩
    apply intervalIntegral.integral_comp_mul_deriv'''
    · rw [uIcc_of_le hN.le]; exact H.cont.mono Icc_subset_Ici_self
    · rw [min_eq_left hN.le, max_eq_right hN.le]; exact fun t ht => hder t ht.1
    · rw [min_eq_left hN.le, max_eq_right hN.le]
      exact (H.X_cont hT.le).mono ((image_mono Ioo_subset_Icc_self).trans (himg.trans hIcc))
    · rw [uIcc_of_le hN.le]
      exact (((H.X_cont hT.le).mono hIcc).integrableOn_Icc).mono_set himg
    · rw [uIcc_of_le hN.le]
      have h1 : IntegrableOn (fun t => (y t - y (t + T)) * r t) (Icc 0 N) := by
        have h2 : IntegrableOn r (Icc 0 N) := by
          rw [integrableOn_Icc_iff_integrableOn_Ioc]
          simpa using hrint.neg
        exact h2.continuousOn_mul hzcont isCompact_Icc
      exact h1.congr_fun (fun t ht => by simp only [Function.comp, hXy t ht]) measurableSet_Icc
  have hint1 : IntervalIntegrable (fun t => (y t ^ 2 - y (t + T) ^ 2) / 2) volume 0 N := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hN.le]
    exact (((hycont.mono Icc_subset_Ici_self).pow 2).sub
      ((hycont.comp (by fun_prop) fun t ht => mem_Ici.2 (by linarith [ht.1])).pow 2)).div_const 2
  have hint2 : IntervalIntegrable (fun t => T * ((y t - y (t + T)) * (-r t))) volume 0 N := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN.le, ← integrableOn_Icc_iff_integrableOn_Ioc]
    refine Integrable.const_mul ?_ T
    refine IntegrableOn.continuousOn_mul hzcont ?_ isCompact_Icc
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  have hmono : (∫ t in (0 : ℝ)..N, (y t ^ 2 - y (t + T) ^ 2) / 2) ≤
      ∫ t in (0 : ℝ)..N, T * ((y t - y (t + T)) * (-r t)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hN.le hint1 hint2 ?_
    intro t ht
    have h1 := hslope t ht.1
    have h2 := hyanti t (t + T) ht.1.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h2), sq_nonneg (y t - y (t + T))]
  have hrhs : (∫ t in (0 : ℝ)..N, T * ((y t - y (t + T)) * (-r t))) = T * ∫ u in ψ N..1, X ψ φ T u := by
    rw [intervalIntegral.integral_const_mul, ← H.zero, intervalIntegral.integral_symm (ψ 0) (ψ N), ← hsub,
      ← intervalIntegral.integral_neg]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hN.le] at ht
    simp only [Function.comp, hXy t ht]
    ring
  have hysq : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun t => y t ^ 2) volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    refine (hycont.pow 2).mono fun t ht => ?_
    exact mem_Ici.2 ((le_min ha hb).trans ht.1)
  have hlhs : (∫ t in (0 : ℝ)..N, (y t ^ 2 - y (t + T) ^ 2) / 2) =
      ((∫ t in (0 : ℝ)..T, y t ^ 2) - ∫ t in N..N + T, y t ^ 2) / 2 := by
    have hc : IntervalIntegrable (fun t => y (t + T) ^ 2) volume 0 N := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hN.le]
      exact (hycont.comp (by fun_prop) fun t ht => mem_Ici.2 (by linarith [ht.1])).pow 2
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hysq 0 N le_rfl hN.le) hc,
      intervalIntegral.integral_comp_add_right (fun t => y t ^ 2) T, zero_add]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hysq 0 T le_rfl hT.le)
      (hysq T (N + T) hT.le (by linarith))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hysq 0 N le_rfl hN.le)
      (hysq N (N + T) hN.le (by linarith))
    linarith
  have hlow : T * (ψ T - ψ (2 * T)) ^ 2 ≤ ∫ t in (0 : ℝ)..T, y t ^ 2 := by
    have : (∫ _ in (0 : ℝ)..T, (ψ T - ψ (2 * T)) ^ 2) ≤ ∫ t in (0 : ℝ)..T, y t ^ 2 := by
      refine intervalIntegral.integral_mono_on hT.le (by simp) (hysq 0 T le_rfl hT.le) ?_
      intro t ht
      have h1 := hyanti t T ht.1 ht.2
      have h2 := hy0 T hT.le
      have h3 : y T = ψ T - ψ (2 * T) := by simp only [hy]; ring_nf
      rw [← h3]
      exact pow_le_pow_left₀ h2 h1 2
    simpa using this
  have hupp : (∫ t in N..N + T, y t ^ 2) ≤ T * ψ N ^ 2 := by
    have : (∫ t in N..N + T, y t ^ 2) ≤ ∫ _ in N..N + T, ψ N ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) (hysq N _ hN.le (by linarith)) (by simp) ?_
      intro t ht
      have h0 : 0 ≤ t := hN.le.trans ht.1
      have h1 : y t ≤ ψ N := by
        have := H.psi_nonneg (by linarith : 0 ≤ t + T)
        have := H.anti hN.le ht.1
        simp only [hy]; linarith
      exact pow_le_pow_left₀ (hy0 t h0) h1 2
    simpa using this
  have hfin : T * (((ψ T - ψ (2 * T)) ^ 2 - ψ N ^ 2) / 2) ≤ T * ∫ u in ψ N..1, X ψ φ T u := by
    rw [← hrhs]
    refine le_trans ?_ hmono
    rw [hlhs]
    linarith
  exact le_of_mul_le_mul_left hfin hT

/-- Step 2 of the proof. -/
lemma IsGenerator.X_integral (H : IsGenerator ψ φ) {T : ℝ} (hT : 0 < T) :
    (ψ T - ψ (2 * T)) ^ 2 / 2 ≤ ∫ u in (0 : ℝ)..1, X ψ φ T u := by
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ((ψ T - ψ (2 * T)) ^ 2 - δ ^ 2) / 2 ≤ ∫ u in (0 : ℝ)..1, X ψ φ T u := by
    intro δ h0 h1
    have hi := H.inv δ h0 h1.le
    have hN : 0 < φ δ := by
      refine lt_of_le_of_ne (H.nonneg δ h0 h1.le) fun h => ?_
      rw [← h, H.zero] at hi
      linarith
    have h2 := H.X_lower hT hN (by rw [hi]; exact h0)
    rw [hi] at h2
    have hI := H.X_int hT.le
    have hs1 : IntervalIntegrable (X ψ φ T) volume 0 δ := hI.mono_set (by
      rw [uIcc_of_le h0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl h1.le)
    have hs2 : IntervalIntegrable (X ψ φ T) volume δ 1 := hI.mono_set (by
      rw [uIcc_of_le h1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0.le le_rfl)
    have h3 := intervalIntegral.integral_add_adjacent_intervals hs1 hs2
    have h4 : 0 ≤ ∫ u in (0 : ℝ)..δ, X ψ φ T u := by
      rw [intervalIntegral.integral_of_le h0.le]
      exact setIntegral_nonneg measurableSet_Ioc fun u hu => H.X_nonneg hT.le hu.1 (hu.2.trans h1.le)
    linarith
  have hlim : Tendsto (fun δ : ℝ => ((ψ T - ψ (2 * T)) ^ 2 - δ ^ 2) / 2) (𝓝[>] 0)
      (𝓝 ((ψ T - ψ (2 * T)) ^ 2 / 2)) := by
    have : Continuous fun δ : ℝ => ((ψ T - ψ (2 * T)) ^ 2 - δ ^ 2) / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ using key δ hδ.1 hδ.2

/-- The sections of an Archimedean copula are integrable. -/
lemma IsArchimedean.int {C : ℝ → ℝ → ℝ} (hC : IsArchimedean C) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    IntervalIntegrable (fun u => C u v) volume 0 1 := by
  obtain ⟨ψ, φ, H, hC⟩ := hC
  have := H.section_int (H.nonneg v hv hv1)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this ⊢
  refine this.congr_fun (fun u hu => ?_) measurableSet_Ioc
  rw [hC u ⟨hu.1.le, hu.2⟩ v ⟨hv.le, hv1⟩, if_neg (by simp [hu.1.ne', hv.ne'])]

/-- **Theorem 6 of the paper for Archimedean copulas.** -/
theorem lam_nonneg {C : ℝ → ℝ → ℝ} (hC : IsArchimedean C) {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 2) :
    0 ≤ Lam h C := by
  obtain ⟨ψ, φ, H, hC⟩ := hC
  have hJ : ∀ v, 0 < v → v ≤ 1 → (∫ u in (0 : ℝ)..1, C u v) = ∫ u in (0 : ℝ)..1, ψ (φ u + φ v) := by
    intro v hv hv1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [hC u ⟨hu.1.le, hu.2⟩ v ⟨hv.le, hv1⟩, if_neg (by simp [hu.1.ne', hv.ne'])]
  have hv : 0 < 1 - h := by linarith
  have hw : 0 < 1 - 2 * h := by linarith
  set T := φ (1 - h) with hTdef
  set T' := φ (1 - 2 * h) with hTdef'
  have hψT : ψ T = 1 - h := H.inv _ hv (by linarith)
  have hψT' : ψ T' = 1 - 2 * h := H.inv _ hw (by linarith)
  have hT'0 : 0 ≤ T' := H.nonneg _ hw (by linarith)
  have hT : 0 < T := by
    refine lt_of_le_of_ne (H.nonneg _ hv (by linarith)) fun h => ?_
    rw [← h, H.zero] at hψT
    linarith
  have hTT : 2 * T ≤ T' := by
    by_contra hlt
    push Not at hlt
    have hc := H.convex.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hT'0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, H.zero, hψT'] at hc
    have := H.strict (by linarith : 0 ≤ 1 / 2 * T') (by linarith : 1 / 2 * T' < T) (by rw [hψT]; exact hv)
    linarith
  set e := ψ (2 * T) - (1 - 2 * h) with he
  have hCe : C (1 - h) (1 - h) = ψ (2 * T) := by
    rw [hC _ ⟨hv.le, by linarith⟩ _ ⟨hv.le, by linarith⟩, if_neg (by simp [hv.ne']), ← hTdef]
    ring_nf
  have hstep1 : (∫ u in (0 : ℝ)..1, ψ (φ u + 2 * T)) - e ≤ ∫ u in (0 : ℝ)..1, ψ (φ u + T') := by
    have h2 : (∫ u in (0 : ℝ)..1, (ψ (φ u + 2 * T) - e)) ≤ ∫ u in (0 : ℝ)..1, ψ (φ u + T') := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((H.section_int (by linarith)).sub (by simp)) (H.section_int hT'0) ?_
      intro u hu
      have hφ := H.nonneg u hu.1 hu.2.le
      have := H.shift (by linarith : (0 : ℝ) ≤ 2 * T) (by linarith : 2 * T ≤ φ u + 2 * T)
        (by linarith : 0 ≤ T' - 2 * T)
      rw [show φ u + 2 * T + (T' - 2 * T) = φ u + T' by ring, show 2 * T + (T' - 2 * T) = T' by ring, hψT'] at this
      linarith
    rw [intervalIntegral.integral_sub (H.section_int (by linarith)) (by simp)] at h2
    simpa using h2
  have hstep2 := H.X_integral hT
  have hX : (∫ u in (0 : ℝ)..1, X ψ φ T u) =
      1 / 2 - 2 * (∫ u in (0 : ℝ)..1, ψ (φ u + T)) + ∫ u in (0 : ℝ)..1, ψ (φ u + 2 * T) := by
    unfold X
    rw [intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_id.sub ((H.section_int hT.le).const_mul 2)) (H.section_int (by linarith)),
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id ((H.section_int hT.le).const_mul 2),
      intervalIntegral.integral_const_mul]
    norm_num
  have hlast : ψ T - ψ (2 * T) = h - e := by rw [hψT, he]; ring
  rw [hlast, hX] at hstep2
  unfold Lam J
  rw [hJ _ hw (by linarith), hJ _ hv (by linarith), hCe, ← hTdef, ← hTdef']
  have : ψ (2 * T) - 1 + 2 * h = e := by rw [he]; ring
  rw [this]
  nlinarith [sq_nonneg e]

/-! ## 5. The EFGM family -/

/-- The value of the functional for the EFGM family. -/
lemma lam_efgm (θ h : ℝ) :
    Lam h (efgm θ) = h ^ 2 * (1 / 2 + 2 / 3 * θ + (1 - θ) * h - θ * h ^ 2 + θ * h ^ 3) := by
  have hJ : ∀ k, J (efgm θ) k = (1 - k) * (1 / 2 + θ * k / 6) := by
    intro k
    unfold J efgm
    have : ∀ u : ℝ, u * (1 - k) + θ * u * (1 - k) * (1 - u) * (1 - (1 - k)) =
        ((1 - k) * (1 + θ * k)) * u - ((1 - k) * θ * k) * u ^ 2 := fun u => by ring
    simp only [this]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  unfold Lam
  rw [hJ, hJ]
  unfold efgm
  ring

/-- The inequality passes to finite mixtures. -/
lemma lam_mixture {D : ℝ → ℝ → ℝ} (hD : D ∈ convexHull ℝ {C | IsArchimedean C}) {h : ℝ} (h0 : 0 < h)
    (h1 : h < 1 / 2) : IntervalIntegrable (fun u => D u (1 - h)) volume 0 1 ∧
      IntervalIntegrable (fun u => D u (1 - 2 * h)) volume 0 1 ∧ 0 ≤ Lam h D := by
  let S : Set (ℝ → ℝ → ℝ) := {D | IntervalIntegrable (fun u => D u (1 - h)) volume 0 1 ∧
      IntervalIntegrable (fun u => D u (1 - 2 * h)) volume 0 1 ∧ 0 ≤ Lam h D}
  have hS : Convex ℝ S := by
    rintro D ⟨d1, d2, d3⟩ E ⟨e1, e2, e3⟩ a b ha hb hab
    refine ⟨(d1.const_mul a).add (e1.const_mul b), (d2.const_mul a).add (e2.const_mul b), ?_⟩
    have : Lam h (a • D + b • E) = a * Lam h D + b * Lam h E := by
      unfold Lam J
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_add (d1.const_mul a) (e1.const_mul b),
        intervalIntegral.integral_add (d2.const_mul a) (e2.const_mul b)]
      simp only [intervalIntegral.integral_const_mul]
      obtain rfl : b = 1 - a := by linarith
      ring
    rw [this]
    positivity
  have hsub : {C | IsArchimedean C} ⊆ S := fun C hC =>
    ⟨hC.int (by linarith) (by linarith), hC.int (by linarith) (by linarith), lam_nonneg hC h0 h1⟩
  exact convexHull_min hsub hS hD

/-- **Corollary 8 of the paper for Archimedean copulas.** For `θ < -3/4` there is an `ε > 0` such that every finite
mixture `D` of Archimedean copulas differs from the EFGM copula by at least `ε` at some point of the unit square. -/
theorem efgm_far {θ : ℝ} (hθ : θ < -(3 / 4)) :
    ∃ ε > 0, ∀ D ∈ convexHull ℝ {C | IsArchimedean C},
      ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, ε ≤ |D u v - efgm θ u v| := by
  obtain ⟨h, h0, h1, hneg⟩ : ∃ h : ℝ, 0 < h ∧ h < 1 / 2 ∧ Lam h (efgm θ) < 0 := by
    have hc : Continuous fun h : ℝ => 1 / 2 + 2 / 3 * θ + (1 - θ) * h - θ * h ^ 2 + θ * h ^ 3 := by fun_prop
    have hlt : ∀ᶠ h in 𝓝[>] (0 : ℝ), 1 / 2 + 2 / 3 * θ + (1 - θ) * h - θ * h ^ 2 + θ * h ^ 3 < 0 := by
      refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
      norm_num
      linarith
    obtain ⟨h, hh, hI⟩ := (hlt.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨h, hI.1, hI.2, by rw [lam_efgm]; exact mul_neg_of_pos_of_neg (by have := hI.1; positivity) hh⟩
  refine ⟨-Lam h (efgm θ) / 5, by linarith, fun D hD => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨d1, d2, d3⟩ := lam_mixture hD h0 h1
  set ε := -Lam h (efgm θ) / 5 with hε
  have hJ : ∀ v ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun u => D u v) volume 0 1 →
      |(∫ u in (0 : ℝ)..1, D u v) - ∫ u in (0 : ℝ)..1, efgm θ u v| ≤ ε := by
    intro v hv hi
    have he : IntervalIntegrable (fun u => efgm θ u v) volume 0 1 := by
      apply Continuous.intervalIntegrable
      unfold efgm
      fun_prop
    rw [← intervalIntegral.integral_sub hi he]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε)
      (f := fun u => D u v - efgm θ u v) (by
        intro u hu
        rw [uIoc_of_le zero_le_one] at hu
        exact (hcon u ⟨hu.1.le, hu.2⟩ v hv).le)
    simpa using this
  have a1 := abs_le.1 (hJ (1 - h) ⟨by linarith, by linarith⟩ d1)
  have a2 := abs_le.1 (hJ (1 - 2 * h) ⟨by linarith, by linarith⟩ d2)
  have a3 := abs_lt.1 (hcon (1 - h) ⟨by linarith, by linarith⟩ (1 - h) ⟨by linarith, by linarith⟩)
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hE : Lam h (efgm θ) = -5 * ε := by rw [hε]; ring
  unfold Lam J at d3 hE
  nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, mul_pos h0 hεpos]

/-- A test of the definition: the product copula is Archimedean, with `ψ t = exp (-t)` and `φ u = -log u`. -/
theorem isArchimedean_prod : IsArchimedean fun u v => u * v := by
  refine ⟨fun t => Real.exp (-t), fun u => -Real.log u, ⟨?_, ?_, by simp, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    have := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    rwa [show -(a * x + b * y) = a * -x + b * -y by ring]
  · fun_prop
  · exact Real.tendsto_exp_neg_atTop_nhds_zero
  · intro u hu hu1
    exact neg_nonneg.2 (Real.log_nonpos hu.le hu1)
  · intro u hu _
    simp [Real.exp_log hu]
  · intro u hu v hv
    split_ifs with h
    · rcases h with h | h <;> simp [h]
    · push Not at h
      have hu' : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h.1)
      have hv' : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm h.2)
      beta_reduce
      rw [show -(-Real.log u + -Real.log v) = Real.log u + Real.log v by ring, Real.exp_add,
        Real.exp_log hu', Real.exp_log hv']

end CopulaMixtures

#print axioms CopulaMixtures.lam_nonneg
#print axioms CopulaMixtures.efgm_far
#print axioms CopulaMixtures.isArchimedean_prod
