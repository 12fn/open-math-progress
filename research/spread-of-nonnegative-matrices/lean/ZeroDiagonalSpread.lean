import Mathlib
open Matrix Finset Filter Topology Polynomial
open scoped ENNReal NNReal
namespace Spread
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the complex eigenvalues of a real matrix -/
def eigs (A : Matrix ι ι ℝ) : Set ℂ := spectrum ℂ (A.map Complex.ofReal)
/-- the spectral radius: the largest modulus of a complex eigenvalue -/
noncomputable def radius (A : Matrix ι ι ℝ) : ℝ := sSup ((fun z : ℂ => ‖z‖) '' eigs A)
/-- the spread: the largest distance between two complex eigenvalues -/
noncomputable def spread (A : Matrix ι ι ℝ) : ℝ := Metric.diam (eigs A)

lemma eigs_iff (A : Matrix ι ι ℝ) (z : ℂ) :
    z ∈ eigs A ↔ (scalar ι z - A.map Complex.ofReal).det = 0 := by
  rw [eigs, mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_charpoly]

lemma eigs_real_iff (A : Matrix ι ι ℝ) (t : ℝ) :
    (t : ℂ) ∈ eigs A ↔ (scalar ι t - A).det = 0 := by
  rw [eigs_iff]
  have : scalar ι (t : ℂ) - A.map Complex.ofReal = (scalar ι t - A).map Complex.ofRealHom := by
    ext i j
    by_cases h : i = j <;> simp [h, scalar_apply]
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp

lemma eigs_finite (A : Matrix ι ι ℝ) : (eigs A).Finite := by
  apply Set.Finite.subset (A.map Complex.ofReal).charpoly.roots.toFinset.finite_toSet
  intro z hz
  rw [eigs, mem_spectrum_iff_isRoot_charpoly] at hz
  simp [hz.eq_zero, charpoly_monic _ |>.ne_zero]

lemma eigs_nonempty [Nonempty ι] (A : Matrix ι ι ℝ) : (eigs A).Nonempty :=
  spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _

lemma norm_le_radius {A : Matrix ι ι ℝ} {z : ℂ} (hz : z ∈ eigs A) : ‖z‖ ≤ radius A :=
  le_csSup ((eigs_finite A).image _).bddAbove ⟨z, hz, rfl⟩

lemma exists_radius [Nonempty ι] (A : Matrix ι ι ℝ) : ∃ z ∈ eigs A, ‖z‖ = radius A :=
  ((eigs_nonempty A).image _).csSup_mem ((eigs_finite A).image _)

section powers
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- powers of `A / t` tend to zero for `t` above the spectral radius -/
lemma pow_tendsto [Nonempty ι] (A : Matrix ι ι ℝ) {t : ℝ} (h0 : 0 < t) (ht : radius A < t) (i j : ι) :
    Tendsto (fun N : ℕ => (A ^ N) i j / t ^ N) atTop (𝓝 0) := by
  have : Nontrivial (Matrix ι ι ℂ) := inferInstance
  have : CompleteSpace (Matrix ι ι ℂ) := inferInstanceAs (CompleteSpace (ι → ι → ℂ))
  set B := A.map Complex.ofReal with hB
  obtain ⟨s, hs1, hs2⟩ := exists_between ht
  have hs0 : 0 ≤ s := by
    obtain ⟨z, _, hz⟩ := exists_radius A
    linarith [norm_nonneg z]
  have hr : spectralRadius ℂ B < (s.toNNReal : ℝ≥0∞) := by
    apply spectrum.spectralRadius_lt_of_forall_lt
    intro z hz
    rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.coe_toNNReal _ hs0]
    exact (norm_le_radius hz).trans_lt hs1
  have hg := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius B).eventually_lt_const hr
  have hb : ∀ᶠ N : ℕ in atTop, |(A ^ N) i j / t ^ N| ≤ (s / t) ^ N := by
    filter_upwards [hg, eventually_gt_atTop 0] with N hN hN0
    have hN' : (‖B ^ N‖₊ : ℝ≥0∞) ≤ (s.toNNReal : ℝ≥0∞) ^ N := by
      have := ENNReal.rpow_le_rpow hN.le (by positivity : (0:ℝ) ≤ N)
      rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one,
        ENNReal.rpow_natCast] at this
    have h1 : ‖B ^ N‖ ≤ s ^ N := by
      have h2 : ‖B ^ N‖₊ ≤ s.toNNReal ^ N := by exact_mod_cast hN'
      have h3 := NNReal.coe_le_coe.2 h2
      rwa [coe_nnnorm, NNReal.coe_pow, Real.coe_toNNReal _ hs0] at h3
    have h2 : ‖(B ^ N) i j‖ ≤ ‖B ^ N‖ := by
      rw [linfty_opNorm_def]
      have h3 : ‖(B ^ N) i j‖₊ ≤ ∑ k, ‖(B ^ N) i k‖₊ :=
        single_le_sum (f := fun k => ‖(B ^ N) i k‖₊) (fun _ _ => zero_le) (mem_univ j)
      have h4 := le_sup (f := fun i => ∑ k, ‖(B ^ N) i k‖₊) (mem_univ i)
      exact_mod_cast h3.trans h4
    have h3 : (B ^ N) i j = (((A ^ N) i j : ℝ) : ℂ) := by
      have : B ^ N = (A ^ N).map Complex.ofRealHom := by
        rw [hB]
        exact (map_pow (Complex.ofRealHom.mapMatrix (m := ι)) A N).symm
      rw [this]; rfl
    rw [h3, Complex.norm_real, Real.norm_eq_abs] at h2
    rw [abs_div, abs_of_pos (pow_pos h0 N), div_pow]
    gcongr
    exact h2.trans h1
  exact squeeze_zero_norm' hb
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one h0).2 hs2))

end powers

lemma pow_nonneg' {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (N : ℕ) : ∀ i j, 0 ≤ (A ^ N) i j := by
  induction N with
  | zero => intro i j; by_cases h : i = j <;> simp [h]
  | succ N ih =>
    intro i j
    rw [pow_succ, mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

/-- above the spectral radius the resolvent of a nonnegative matrix is nonnegative -/
lemma inv_nonneg' [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {t : ℝ} (h0 : 0 < t)
    (ht : radius A < t) (i j : ι) : 0 ≤ ((scalar ι t - A)⁻¹) i j := by
  have hdet : IsUnit (scalar ι t - A).det := by
    rw [isUnit_iff_ne_zero]
    intro h
    have := norm_le_radius ((eigs_real_iff A t).2 h)
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le] at this
    linarith
  set M := (scalar ι t - A)⁻¹ with hM
  have key : ∀ N : ℕ, ∑ k ∈ range N, (1 / t ^ (k + 1)) • A ^ k = M - (1 / t ^ N) • (M * A ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      have h1 : M * A ^ (N + 1) = t • (M * A ^ N) - A ^ N := by
        have h2 : M * (scalar ι t - A) = 1 := nonsing_inv_mul _ hdet
        have h3 : M * A = t • M - 1 := by
          rw [mul_sub, scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, mul_one] at h2
          rw [← h2]; abel
        rw [pow_succ', ← mul_assoc, h3, sub_mul, smul_mul_assoc, one_mul]
      rw [h1]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
  have hl : Tendsto (fun N : ℕ => (∑ k ∈ range N, (1 / t ^ (k + 1)) • A ^ k) i j) atTop (𝓝 (M i j)) := by
    simp_rw [key]
    have h2 : Tendsto (fun N : ℕ => M i j - ∑ l, M i l * ((A ^ N) l j / t ^ N)) atTop
        (𝓝 (M i j - ∑ l, M i l * 0)) :=
      tendsto_const_nhds.sub (tendsto_finsetSum _ fun l _ => (pow_tendsto A h0 ht l j).const_mul _)
    simp only [mul_zero, sum_const_zero, sub_zero] at h2
    refine h2.congr fun N => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, mul_sum]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  refine ge_of_tendsto' hl fun N => ?_
  rw [Matrix.sum_apply]
  exact sum_nonneg fun k _ => mul_nonneg (by positivity) (pow_nonneg' hA k i j)

/-- **Perron:** the spectral radius of a nonnegative matrix is an eigenvalue -/
theorem radius_mem [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ((radius A : ℝ) : ℂ) ∈ eigs A := by
  obtain ⟨μ, hμ, hr⟩ := exists_radius A
  have hr0 : 0 ≤ radius A := hr ▸ norm_nonneg _
  set r := radius A with hrd
  rw [eigs_real_iff]
  by_contra hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 ((eigs_iff A μ).1 hμ)
  have hw : ∀ i, r * ‖v i‖ ≤ ∑ j, A i j * ‖v j‖ := by
    intro i
    have h1 := congrFun hv i
    rw [sub_mulVec, Pi.sub_apply, scalar_apply, mulVec_diagonal, Pi.zero_apply, sub_eq_zero] at h1
    rw [← hr, ← norm_mul, h1, mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, map_apply, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
  have hle : ∀ t, r < t → ∀ i, ‖v i‖ ≤ (t - r) * ((scalar ι t - A)⁻¹ *ᵥ fun j => ‖v j‖) i := by
    intro t ht i
    have h0 : 0 < t := hr0.trans_lt ht
    have hd : IsUnit (scalar ι t - A).det := by
      rw [isUnit_iff_ne_zero]
      intro h
      have := norm_le_radius ((eigs_real_iff A t).2 h)
      rw [Complex.norm_real, Real.norm_of_nonneg h0.le] at this
      linarith
    have h1 : (fun j => ‖v j‖) = (scalar ι t - A)⁻¹ *ᵥ ((scalar ι t - A) *ᵥ fun j => ‖v j‖) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
    calc ‖v i‖ = ((scalar ι t - A)⁻¹ *ᵥ ((scalar ι t - A) *ᵥ fun j => ‖v j‖)) i := congrFun h1 i
      _ ≤ ∑ j, (scalar ι t - A)⁻¹ i j * ((t - r) * ‖v j‖) := by
          rw [mulVec, dotProduct]
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (inv_nonneg' hA h0 ht i j)
          rw [sub_mulVec, Pi.sub_apply, scalar_apply, mulVec_diagonal]
          have := hw j
          simp only [mulVec, dotProduct]
          linarith
      _ = (t - r) * ((scalar ι t - A)⁻¹ *ᵥ fun j => ‖v j‖) i := by
          rw [mulVec, dotProduct, mul_sum]
          exact sum_congr rfl fun j _ => by ring
  have hc : ∀ i, ContinuousAt
      (fun t => (t - r) * ((scalar ι t - A)⁻¹ *ᵥ fun j => ‖v j‖) i) r := by
    intro i
    have hcM : Continuous fun t : ℝ => scalar ι t - A := by
      simp only [scalar_apply]
      exact (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)).sub continuous_const
    have : ContinuousAt (fun t => (t - r) *
        ((scalar ι t - A).det⁻¹ * ((scalar ι t - A).adjugate *ᵥ fun j => ‖v j‖) i)) r := by
      refine (by fun_prop : ContinuousAt (fun t => t - r) r).mul
        (((hcM.matrix_det).continuousAt.inv₀ hdet).mul (Continuous.continuousAt ?_))
      exact (continuous_apply i).comp
        (hcM.matrix_adjugate.matrix_mulVec (continuous_const (y := fun j => ‖v j‖)))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, Pi.smul_apply, smul_eq_mul]
  apply hv0
  funext i
  have h1 : Tendsto (fun t => (t - r) * ((scalar ι t - A)⁻¹ *ᵥ fun j => ‖v j‖) i) (𝓝[>] r) (𝓝 0) := by
    have := (hc i).tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : ‖v i‖ ≤ 0 := ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun t ht => hle t ht i)
  simpa using h2


/-- the trace of the square is the sum of the squares of the eigenvalues -/
lemma trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    (B * B).trace = (B.charpoly.roots.map (fun z => z ^ 2)).sum := by
  have hs : B.charpoly = (B.charpoly.roots.map (fun z => X - C z)).prod :=
    ((IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic B.charpoly_monic)
  have key : (B * B).charpoly = (B.charpoly.roots.map (fun z => X - C (z ^ 2))).prod := by
    apply Polynomial.funext
    intro w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t ^ 2 = w := IsAlgClosed.exists_pow_nat_eq w (by norm_num)
    have e1 : ∀ t : ℂ, (scalar ι t - B).det = (B.charpoly.roots.map (fun z => t - z)).prod := by
      intro t
      rw [← eval_charpoly]
      conv_lhs => rw [hs]
      rw [eval_multiset_prod, Multiset.map_map]
      simp
    have e2 : scalar ι w - B * B = (scalar ι t - B) * (scalar ι t + B) := by
      have hc : scalar ι t * B = B * scalar ι t := (scalar_commute t (fun _ => Commute.all _ _) B)
      have hw : scalar ι w = scalar ι t * scalar ι t := by rw [← ht, sq, map_mul]
      rw [sub_mul, mul_add, mul_add, hw, hc]; abel
    have e3 : (scalar ι t + B).det = (B.charpoly.roots.map (fun z => t + z)).prod := by
      have h1 : scalar ι t + B = -(scalar ι (-t) - B) := by rw [map_neg]; abel
      have hcard : B.charpoly.roots.card = Fintype.card ι := by
        rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
      have h2 : (B.charpoly.roots.map (fun z => t + z)) =
          B.charpoly.roots.map (fun z => (-1) * (-t - z)) :=
        Multiset.map_congr rfl (fun z _ => by ring)
      rw [h1, det_neg, e1, ← hcard, h2, Multiset.prod_map_mul, Multiset.map_const',
        Multiset.prod_replicate]
    rw [eval_charpoly, e2, det_mul, e1, e3, ← Multiset.prod_map_mul, eval_multiset_prod,
      Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp [← ht]; ring
  rw [trace_eq_sum_roots_charpoly, key]
  have : (B.charpoly.roots.map (fun z => X - C (z ^ 2))) =
      ((B.charpoly.roots.map (fun z => z ^ 2)).map (fun z => X - C z)) := by
    rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C]

/-- a function that is convex in each variable is largest at a corner of the cube -/
lemma corner {ι : Type*} (N : ℝ) (hN : 1 ≤ N) (y : ι → ℝ) (S : Finset ι) :
    (∀ i ∈ S, 0 ≤ y i ∧ y i ≤ 1) → ∀ c : ℝ, ∃ m : ℕ, m ≤ S.card ∧
      N * ∑ i ∈ S, y i ^ 2 - (∑ i ∈ S, y i + c) ^ 2 ≤ N * m - (m + c) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _ c; exact ⟨0, by simp, by simp⟩
  | insert a S ha ih =>
    intro h c
    obtain ⟨m, hm, h1⟩ := ih (fun i hi => h i (mem_insert_of_mem hi)) (c + y a)
    obtain ⟨h0, h2⟩ := h a (mem_insert_self _ _)
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha]
    by_cases hc : N * y a ^ 2 - (m + c + y a) ^ 2 ≤ - (m + c) ^ 2
    · exact ⟨m, by omega, by nlinarith⟩
    · refine ⟨m + 1, by omega, ?_⟩
      push_cast
      have : N * y a ^ 2 - (m + c + y a) ^ 2 ≤ N - (m + c + 1) ^ 2 := by
        push Not at hc
        rcases h0.eq_or_lt with h0 | h0
        · rw [← h0] at hc; nlinarith
        · by_contra h3
          push Not at h3
          nlinarith [mul_pos h0 (sub_pos.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 hc).le,
            mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h2)) (sub_nonneg.2 hN)]
      nlinarith


/-- the inequality between the spectral radius and the spread, for one of the corners `m` -/
lemma corner_ineq {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {i₀ : ι} (h0 : A i₀ i₀ = 0)
    (hr : 0 < radius A) (hn : 2 ≤ Fintype.card ι) :
    0 < spread A ∧ ∃ m : ℕ, m ≤ Fintype.card ι - 1 ∧
      (Fintype.card ι : ℝ) * (radius A / spread A) ^ 2 - 2 * m * (radius A / spread A) + m ^ 2
        - (Fintype.card ι - 1) * m ≤ 0 := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  set r := radius A
  set s := spread A
  set n : ℝ := (Fintype.card ι : ℝ) with hnd
  have hn' : (2:ℝ) ≤ n := by rw [hnd]; exact_mod_cast hn
  set B := A.map Complex.ofReal with hB
  set R := B.charpoly.roots with hR
  let κ := R.ToType
  let l : κ → ℂ := fun k => k.1
  have hl : (univ : Finset κ).val.map l = R := Multiset.map_univ_coe R
  have hmem : ∀ k, l k ∈ eigs A := fun k => by
    rw [eigs, mem_spectrum_iff_isRoot_charpoly]
    exact isRoot_of_mem_roots (Multiset.coe_mem)
  have hcard : (Fintype.card κ : ℝ) = n := by
    have h1 : Fintype.card κ = R.card := Multiset.card_coe R
    rw [h1, hR, ← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots,
      charpoly_natDegree_eq_dim]
  have ht1 : ∑ k, l k = (A.trace : ℂ) := by
    have h1 : B.trace = (A.trace : ℂ) := by simp [hB, Matrix.trace]
    rw [← h1, trace_eq_sum_roots_charpoly, ← hR]
    exact congrArg Multiset.sum hl
  have ht2 : ∑ k, l k ^ 2 = ((A * A).trace : ℂ) := by
    have h1 : (B * B).trace = ((A * A).trace : ℂ) := by simp [hB, Matrix.trace, mul_apply]
    rw [← h1, trace_sq, ← hR]
    have h2 := congrArg (fun S : Multiset ℂ => (S.map (fun z => z ^ 2)).sum) hl
    simp only [Multiset.map_map] at h2
    exact h2
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, l k₀ = (r : ℂ) := by
    have h1 := radius_mem hA
    rw [eigs, mem_spectrum_iff_isRoot_charpoly] at h1
    have h2 : ((r : ℝ) : ℂ) ∈ R := (mem_roots (charpoly_monic _).ne_zero).2 h1
    rw [← hl] at h2
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.1 h2
    exact ⟨k, hk⟩
  let x : κ → ℝ := fun k => r - (l k).re
  have hx0 : ∀ k, 0 ≤ x k := fun k =>
    sub_nonneg.2 ((Complex.re_le_norm _).trans (norm_le_radius (hmem k)))
  have hxs : ∀ k, x k ≤ s := fun k => by
    have h1 : dist (r : ℂ) (l k) ≤ s := Metric.dist_le_diam_of_mem (eigs_finite A).isBounded
      (radius_mem hA) (hmem k)
    have h2 := Complex.re_le_norm ((r : ℂ) - l k)
    rw [Complex.dist_eq] at h1
    simpa [x] using h2.trans h1
  have hxk : x k₀ = 0 := by simp [x, hk₀]
  -- the two trace identities
  have hs1 : ∑ k, x k = ∑ i, (r - A i i) := by
    have h1 := congrArg Complex.re ht1
    rw [Complex.re_sum, Complex.ofReal_re] at h1
    simp only [x, sum_sub_distrib, h1, sum_const, card_univ, nsmul_eq_mul, hcard, Matrix.trace, Matrix.diag, n]
  have hs2 : ∑ i, (r - A i i) ^ 2 ≤ ∑ k, x k ^ 2 := by
    have h1 := congrArg Complex.re ht1
    have h2 := congrArg Complex.re ht2
    rw [Complex.re_sum, Complex.ofReal_re] at h1 h2
    have h3 : ∑ i, A i i ^ 2 ≤ (A * A).trace := by
      rw [Matrix.trace]
      refine sum_le_sum fun i _ => ?_
      rw [Matrix.diag, mul_apply, sq]
      exact single_le_sum (f := fun j => A i j * A j i) (fun j _ => mul_nonneg (hA i j) (hA j i))
        (mem_univ i)
    have h4 : ∑ k, (r ^ 2 - 2 * r * (l k).re + (l k ^ 2).re) ≤ ∑ k, x k ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      simp only [x, sq, Complex.mul_re]
      nlinarith [mul_self_nonneg (l k).im]
    refine le_trans ?_ h4
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
    rw [← mul_sum]
    simp only [Matrix.trace, Matrix.diag] at h3 ⊢
    rw [hnd]
    linarith
  -- Cauchy-Schwarz on the diagonal entries without the zero
  have hcs : (n - 1) * r ^ 2 + (∑ k, x k - r) ^ 2 ≤ (n - 1) * ∑ k, x k ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := univ.erase i₀) (f := fun i => r - A i i)
    have h2 := add_sum_erase univ (fun i => r - A i i) (mem_univ i₀)
    have h3 := add_sum_erase univ (fun i => (r - A i i) ^ 2) (mem_univ i₀)
    have h4 : (((univ.erase i₀).card : ℕ) : ℝ) = n - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]; simp [n]
    simp only [h0, sub_zero] at h2 h3
    rw [h4] at h1
    rw [hs1, ← h2]
    have h5 : (n - 1) * (r ^ 2 + ∑ i ∈ univ.erase i₀, (r - A i i) ^ 2) ≤ (n - 1) * ∑ k, x k ^ 2 :=
      mul_le_mul_of_nonneg_left (h3 ▸ hs2) (by linarith)
    rw [add_sub_cancel_left]
    linarith
  have hs : 0 < s := by
    by_contra hs
    have h1 : ∀ k, x k = 0 := fun k => le_antisymm ((hxs k).trans (not_lt.1 hs)) (hx0 k)
    simp only [h1, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hcs
    nlinarith [pow_pos hr 2]
  refine ⟨hs, ?_⟩
  obtain ⟨m, hm, h1⟩ := corner (n - 1) (by linarith) (fun k => x k / s) (univ.erase k₀)
    (fun k _ => ⟨div_nonneg (hx0 k) hs.le, (div_le_one hs).2 (hxs k)⟩) (-(r / s))
  refine ⟨m, ?_, ?_⟩
  · rw [card_erase_of_mem (mem_univ _), card_univ] at hm
    have : Fintype.card κ = Fintype.card ι := by exact_mod_cast hcard.trans hnd
    omega
  · have h2 := add_sum_erase univ (fun k => x k / s) (mem_univ k₀)
    have h3 := add_sum_erase univ (fun k => (x k / s) ^ 2) (mem_univ k₀)
    simp only [hxk, zero_div, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2 h3
    rw [h2, h3, ← sum_div] at h1
    simp only [div_pow] at h1
    rw [← sum_div] at h1
    have h4 : (n - 1) * (r / s) ^ 2 + ((∑ k, x k) / s + -(r / s)) ^ 2
        ≤ (n - 1) * ((∑ k, x k ^ 2) / s ^ 2) := by
      have h5 := div_le_div_of_nonneg_right hcs (sq_nonneg s)
      have h6 : (n - 1) * (r / s) ^ 2 + ((∑ k, x k) / s + -(r / s)) ^ 2
          = ((n - 1) * r ^ 2 + (∑ k, x k - r) ^ 2) / s ^ 2 := by ring
      rw [h6, ← mul_div_assoc]
      exact h5
    nlinarith

/-- **Theorem 1.** For a nonnegative matrix of size at least 2 with a zero on the diagonal and a
positive spectral radius: spread ≥ 2/(1 + √n) times the spectral radius. -/
theorem lower_bound {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {i₀ : ι} (h0 : A i₀ i₀ = 0)
    (hr : 0 < radius A) (hn : 2 ≤ Fintype.card ι) :
    2 / (1 + √(Fintype.card ι)) ≤ spread A / radius A := by
  obtain ⟨hs, m, -, h⟩ := corner_ineq hA h0 hr hn
  have ht : 0 < radius A / spread A := div_pos hr hs
  have e : spread A / radius A = 1 / (radius A / spread A) := by field_simp
  rw [e]
  set t := radius A / spread A
  have hw : 1 < √(Fintype.card ι : ℝ) := by
    rw [Real.lt_sqrt zero_le_one]
    have : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have hw2 : √(Fintype.card ι : ℝ) ^ 2 = Fintype.card ι := Real.sq_sqrt (by positivity)
  rw [← hw2] at h
  set w := √(Fintype.card ι : ℝ)
  rw [div_le_div_iff₀ (by linarith) ht]
  have h1 : (2 * w * t) ^ 2 ≤ (2 * t + w ^ 2 - 1) ^ 2 := by
    nlinarith [sq_nonneg (2 * (m:ℝ) - (2 * t + w ^ 2 - 1))]
  have h2 : 2 * w * t ≤ 2 * t + w ^ 2 - 1 := abs_le_of_sq_le_sq' h1 (by nlinarith) |>.2
  nlinarith

/-- **Theorem 1, form with integers.** -/
theorem lower_bound_corner {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {i₀ : ι} (h0 : A i₀ i₀ = 0)
    (hr : 0 < radius A) (hn : 2 ≤ Fintype.card ι) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card ι - 1 ∧
      Fintype.card ι / (m + √(m * (Fintype.card ι - 1) * (Fintype.card ι - m)))
        ≤ spread A / radius A := by
  obtain ⟨hs, m, hm, h⟩ := corner_ineq hA h0 hr hn
  have ht : 0 < radius A / spread A := div_pos hr hs
  have e : spread A / radius A = 1 / (radius A / spread A) := by field_simp
  rw [e]
  set t := radius A / spread A
  have hn' : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ) with hnd
  have hm1 : 1 ≤ m := by
    by_contra hm1
    have : m = 0 := by omega
    subst this
    norm_num at h
    nlinarith [mul_pos (by linarith : 0 < n) (pow_pos ht 2)]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  refine ⟨m, hm1, hm, ?_⟩
  rw [div_le_div_iff₀ (by positivity) ht, one_mul]
  have h1 : (n * t - m) ^ 2 ≤ m * (n - 1) * (n - m) := by nlinarith
  linarith [Real.le_sqrt_of_sq_le h1]

/-- The set of all quotients spread / spectral radius for nonnegative `n × n` matrices with a zero
on the diagonal and a positive spectral radius. -/
def quotients (n : ℕ) : Set ℝ :=
  {q | ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ A i j) ∧ (∃ i, A i i = 0) ∧ 0 < radius A ∧
    q = spread A / radius A}

/-- Drnovšek's constant -/
noncomputable def k (n : ℕ) : ℝ := sInf (quotients n)

lemma of_eigs {A : Matrix ι ι ℝ} {a b : ℝ} (hb : 0 ≤ b) (hab : b < a)
    (h : ∀ z : ℂ, z ∈ eigs A ↔ z = a ∨ z = b) : radius A = a ∧ spread A = a - b := by
  have he : eigs A = {(a : ℂ), (b : ℂ)} := by ext z; simp [h]
  constructor
  · rw [radius, he, Set.image_pair, csSup_pair, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hb, Real.norm_of_nonneg (hb.trans hab.le), sup_of_le_left hab.le]
  · rw [spread, he, Metric.diam_pair, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]

lemma least_of {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (i : Fin n) (h0 : A i i = 0) {a b : ℝ} (hb : 0 ≤ b) (hab : b < a)
    (h : ∀ z : ℂ, z ∈ eigs A ↔ z = a ∨ z = b) {q : ℝ} (hq : q = (a - b) / a)
    (hc : ∀ m : ℕ, m ≤ n - 1 → ∀ t : ℝ, 0 < t → n * t ^ 2 - 2 * m * t + m ^ 2 - (n - 1) * m ≤ 0 →
      t * q ≤ 1) : IsLeast (quotients n) q ∧ k n = q := by
  obtain ⟨h1, h2⟩ := of_eigs hb hab h
  have hl : IsLeast (quotients n) q := by
    refine ⟨⟨A, hA, ⟨i, h0⟩, by rw [h1]; linarith, by rw [h1, h2, hq]⟩, ?_⟩
    rintro _ ⟨C, hC, ⟨j, hj⟩, hr, rfl⟩
    obtain ⟨hs, m, hm, h⟩ := corner_ineq hC hj hr (by simpa using hn)
    simp only [Fintype.card_fin] at hm h
    have := hc m hm _ (div_pos hr hs) h
    rw [le_div_iff₀ hr]
    rw [div_mul_eq_mul_div, div_le_one hs] at this
    linarith
  exact ⟨hl, hl.csInf_eq⟩

theorem k_two : IsLeast (quotients 2) 1 ∧ k 2 = 1 := by
  refine least_of le_rfl !![0, 1; 0, 2] ?_ 0 rfl (a := 2) (b := 0) le_rfl (by norm_num) ?_
    (by norm_num) ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro z
    rw [eigs_iff]
    simp [det_fin_two, scalar_apply, sub_eq_zero, or_comm]
  · intro m hm t ht h
    interval_cases m <;> norm_num at h ⊢ <;> nlinarith

theorem k_three : IsLeast (quotients 3) (3 / 4) ∧ k 3 = 3 / 4 := by
  refine least_of (by norm_num) !![0, 2, 0; 0, 3, 1; 2, 0, 3] ?_ 0 rfl (a := 4) (b := 1)
    (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro z
    have : (scalar (Fin 3) z - (!![0, 2, 0; 0, 3, 1; 2, 0, 3] : Matrix (Fin 3) (Fin 3) ℝ).map
        Complex.ofReal).det = (z - 4) * (z - 1) ^ 2 := by
      simp [det_fin_three, scalar_apply]; ring
    rw [eigs_iff, this]
    simp [sub_eq_zero]
  · intro m hm t ht h
    interval_cases m <;> norm_num at h ⊢ <;> nlinarith

/-- **k₄ = 2/3** -/
theorem k_four : IsLeast (quotients 4) (2 / 3) ∧ k 4 = 2 / 3 := by
  refine least_of (by norm_num) !![0, 3, 0, 0; 0, 4, 2, 0; 2, 0, 4, 1; 0, 2, 0, 4] ?_ 0 rfl
    (a := 6) (b := 2) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro z
    have : (scalar (Fin 4) z - (!![0, 3, 0, 0; 0, 4, 2, 0; 2, 0, 4, 1; 0, 2, 0, 4] :
        Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal).det = (z - 6) * (z - 2) ^ 3 := by
      simp [det_succ_row_zero, Fin.sum_univ_succ, scalar_apply, Fin.succAbove]; ring
    rw [eigs_iff, this]
    simp [sub_eq_zero]
  · intro m hm t ht h
    interval_cases m <;> norm_num at h ⊢ <;> nlinarith

/-- **k₅ = 5/8** -/
theorem k_five : IsLeast (quotients 5) (5 / 8) ∧ k 5 = 5 / 8 := by
  refine least_of (by norm_num)
    !![0, 4, 0, 0, 0; 0, 5, 3, 0, 0; 2, 0, 5, 2, 0; 0, 2, 0, 5, 1; 2, 0, 2, 0, 5] ?_ 0 rfl
    (a := 8) (b := 3) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro z
    have : (scalar (Fin 5) z -
        (!![0, 4, 0, 0, 0; 0, 5, 3, 0, 0; 2, 0, 5, 2, 0; 0, 2, 0, 5, 1; 2, 0, 2, 0, 5] :
        Matrix (Fin 5) (Fin 5) ℝ).map Complex.ofReal).det = (z - 8) * (z - 3) ^ 4 := by
      simp [det_succ_row_zero, Fin.sum_univ_succ, scalar_apply, Fin.succAbove]; ring
    rw [eigs_iff, this]
    simp [sub_eq_zero]
  · intro m hm t ht h
    interval_cases m <;> norm_num at h ⊢ <;> nlinarith

end Spread

#print axioms Spread.radius_mem
#print axioms Spread.lower_bound
#print axioms Spread.lower_bound_corner
#print axioms Spread.k_two
#print axioms Spread.k_three
#print axioms Spread.k_four
#print axioms Spread.k_five
