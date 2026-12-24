import Mathlib

/-!
# Nonreal roots of the difference of two Taylor polynomials

`P f r c` is the Taylor polynomial of order `r` of `f` at `c`, and `D f r a b = P_b - P_a`,
`0 < a < b`. A. Horwitz, *Means and nonreal intersection points of Taylor polynomials*,
J. Class. Anal. 6 (2015) 1-28, p. 26, asks where the real parts of the nonreal roots of
`P_b - P_a` are.

* `eval_D`: the integral formula for `P_b - P_a`.
* `conjecture1_even`: Conjecture 1 holds for every even `r`: if `f^(r+1)` has no zero on `[a, b]`,
  some pair of conjugate nonreal roots has its real part in `(a, b)`.
* `conjecture1_odd`: Conjecture 1 holds for every odd `r ≥ 5`; `conjecture1`: so it holds for every
  `r ≥ 2` except `r = 3`.
* `three_false`: the example of the paper for `r = 3`; `conjecture1_iff`: for `r ≥ 2` the statement of
  Conjecture 1 is true exactly if `r ≠ 3`.
* `log_concave_case`: for `r = 2, 3, 4` every nonreal root has its real part in `(a, b)`, if
  `log |f^(r+1)|` is concave on `[a, b]`.
* `conjecture2_le_four`: so Conjecture 2 (the case `f(x) = x^n`) holds for `r ≤ 4`.
* `root_beyond`, `conjecture2_false`: Conjecture 2 fails for every `r ≥ 5`.
* `example_12`: the example `f(x) = x^12`, `r = 7`, `a = 1`, `b = 10`.

The proofs follow `PROOF.md`.
-/

open Polynomial Finset Set intervalIntegral
open scoped Nat Topology
noncomputable section
namespace TaylorNonreal

/-- The Taylor polynomial of order `r` of `f` at `c`. -/
def P (f : ℝ → ℝ) (r : ℕ) (c : ℝ) : ℝ[X] :=
  ∑ k ∈ range (r + 1), C (iteratedDeriv k f c / k !) * (X - C c) ^ k

/-- `D f r a b = P_b - P_a`. -/
def D (f : ℝ → ℝ) (r : ℕ) (a b : ℝ) : ℝ[X] := P f r b - P f r a

/-! ## The integral formula -/

lemma eval_P (f : ℝ → ℝ) (r : ℕ) (c x : ℝ) :
    (P f r c).eval x = ∑ k ∈ range (r + 1), iteratedDeriv k f c / k ! * (x - c) ^ k := by
  simp [P, eval_finsetSum]

lemma hasDerivAt_eval_P {f : ℝ → ℝ} {r : ℕ} {c : ℝ} (x : ℝ)
    (h : ∀ k ≤ r, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f c) c) :
    HasDerivAt (fun c => (P f r c).eval x) (iteratedDeriv (r + 1) f c / r ! * (x - c) ^ r) c := by
  simp only [eval_P]
  induction r with
  | zero => simpa using (h 0 le_rfl)
  | succ r ih =>
    simp only [sum_range_succ _ (r + 1)]
    have h1 := ih fun k hk => h k (by omega)
    have h2 := ((h (r + 1) le_rfl).div_const ((r + 1)! : ℝ)).mul (monomial_has_deriv_aux c x r)
    refine (h1.add h2).congr_deriv ?_
    rw [Nat.factorial_succ]
    have : (r ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma hasDerivAt_iter {f : ℝ → ℝ} {r : ℕ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (r + 1) f s) {c : ℝ} (hc : c ∈ s) {k : ℕ} (hk : k ≤ r) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f c) c := by
  have h1 := hf.differentiableOn_iteratedDerivWithin (m := k)
    (by exact_mod_cast Nat.lt_succ_of_le hk) hs.uniqueDiffOn
  have h2 : DifferentiableOn ℝ (iteratedDeriv k f) s :=
    h1.congr fun x hx => (iteratedDerivWithin_of_isOpen hs hx).symm
  rw [iteratedDeriv_succ]
  exact (h2.differentiableAt (hs.mem_nhds hc)).hasDerivAt

lemma continuousOn_iter {f : ℝ → ℝ} {r : ℕ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (r + 1) f s) : ContinuousOn (iteratedDeriv (r + 1) f) s :=
  (hf.continuousOn_iteratedDerivWithin (m := r + 1) (by norm_cast) hs.uniqueDiffOn).congr
    fun x hx => (iteratedDerivWithin_of_isOpen hs hx).symm

variable {f : ℝ → ℝ} {r : ℕ} {a b : ℝ}

/-- `P_b(x) - P_a(x) = ∫_a^b f^(r+1)(t)/r! * (x-t)^r dt`. -/
lemma eval_D {s : Set ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ (r + 1) f s) (hab : a ≤ b)
    (hI : Icc a b ⊆ s) (x : ℝ) :
    (D f r a b).eval x = ∫ t in a..b, iteratedDeriv (r + 1) f t / r ! * (x - t) ^ r := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun c => (P f r c).eval x)]
  · simp [D]
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact hasDerivAt_eval_P x fun k hk => hasDerivAt_iter hs hf (hI ht) hk
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (((continuousOn_iter hs hf).mono hI).div_const _).mul (by fun_prop)

lemma natDegree_P_le (f : ℝ → ℝ) (r : ℕ) (c : ℝ) : (P f r c).natDegree ≤ r := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow, natDegree_X_sub_C]
  simp at hk; omega

lemma coeff_P (f : ℝ → ℝ) (r : ℕ) (c : ℝ) : (P f r c).coeff r = iteratedDeriv r f c / r ! := by
  rw [P, finsetSum_coeff, sum_range_succ, sum_eq_zero, zero_add, coeff_C_mul]
  · have h := (monic_X_sub_C c).pow r
    have h2 : ((X - C c) ^ r).natDegree = r := by simp
    rw [Monic, leadingCoeff, h2] at h
    simp [h]
  · intro k hk
    apply coeff_eq_zero_of_natDegree_lt
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    rw [natDegree_pow, natDegree_X_sub_C]
    simp at hk; omega

lemma natDegree_D_le : (D f r a b).natDegree ≤ r :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_P_le ..) (natDegree_P_le ..))

lemma coeff_D {s : Set ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ (r + 1) f s) (hab : a ≤ b)
    (hI : Icc a b ⊆ s) :
    (D f r a b).coeff r = ∫ t in a..b, iteratedDeriv (r + 1) f t / r ! := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun c => iteratedDeriv r f c / r !)]
  · simp [D, coeff_P]
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hasDerivAt_iter hs hf (hI ht) le_rfl).div_const _
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((continuousOn_iter hs hf).mono hI).div_const _

/-! ## Products over the complex roots -/

lemma splits_map (p : ℝ[X]) : (p.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _

lemma norm_eval_ge {p : ℝ[X]} {r : ℕ} (hr : p.natDegree = r) (w : ℂ) {h : ℝ} (h0 : 0 ≤ h)
    (hz : ∀ z : ℂ, aeval z p = 0 → h ≤ ‖w - z‖) : |p.coeff r| * h ^ r ≤ ‖aeval w p‖ := by
  set q := p.map (algebraMap ℝ ℂ) with hq
  have e : aeval w p = q.eval w := by simp [hq, aeval_def, eval_map]
  have hc : q.roots.card = r := by
    rw [← (splits_map p).natDegree_eq_card_roots, natDegree_map, hr]
  rw [e, (splits_map p).eval_eq_prod_roots, norm_mul]
  have hl : ‖q.leadingCoeff‖ = |p.coeff r| := by
    rw [hq, leadingCoeff_map, leadingCoeff, hr]; simp
  rw [hl]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have : ∀ s : Multiset ℂ, (∀ z ∈ s, h ≤ ‖w - z‖) → h ^ s.card ≤ ‖(s.map fun z => w - z).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs z (by simp)) (ih fun y hy => hs y (by simp [hy])) (by positivity)
        (norm_nonneg _)
  rw [← hc]
  refine this _ fun z hz' => hz z ?_
  have := (mem_roots'.1 hz').2
  simpa [hq, aeval_def, eval_map, IsRoot] using this

/-! ## Conjecture 1 for even `r` -/

/-- For a function without zeros on the interval, the sign is constant. -/
lemma sign_const {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (h0 : ∀ t ∈ Icc a b, w t ≠ 0) :
    (∀ t ∈ Icc a b, 0 < w t) ∨ ∀ t ∈ Icc a b, w t < 0 := by
  by_contra! h
  obtain ⟨⟨s, hs, h1⟩, t, ht, h2⟩ := h
  obtain ⟨u, hu, h3⟩ := isPreconnected_Icc.intermediate_value hs ht hw ⟨h1, h2⟩
  exact h0 u hu h3

lemma even_core {w : ℝ → ℝ} (hab : a < b) (hw : ContinuousOn w (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < w t) (hr : Even r) (hr0 : 0 < r) :
    (∀ x, 0 < ∫ t in a..b, w t * (x - t) ^ r) ∧ 0 < ∫ t in a..b, w t ∧
    (∫ t in a..b, w t * ((a + b) / 2 - t) ^ r) < (∫ t in a..b, w t) * ((b - a) / 2) ^ r := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · refine integral_pos hab (hw.mul (by fun_prop)) (fun t ht =>
      mul_nonneg (hp t (Ioc_subset_Icc_self ht)).le (hr.pow_nonneg _)) ?_
    rcases eq_or_ne x a with h | h
    · exact ⟨b, by simp [hab.le], mul_pos (hp b (by simp [hab.le]))
        (hr.pow_pos (by rw [h]; exact (sub_neg.2 hab).ne))⟩
    · exact ⟨a, by simp [hab.le], mul_pos (hp a (by simp [hab.le])) (hr.pow_pos (sub_ne_zero.2 h))⟩
  · exact integral_pos hab hw (fun t ht => (hp t (Ioc_subset_Icc_self ht)).le)
      ⟨a, by simp [hab.le], hp a (by simp [hab.le])⟩
  · rw [← integral_mul_const]
    refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab (hw.mul (by fun_prop))
      (hw.mul (by fun_prop)) (fun t ht => ?_) ⟨(a + b) / 2, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (hp t (Ioc_subset_Icc_self ht)).le
      rw [← hr.pow_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    · constructor <;> linarith
    · have : 0 < ((b - a) / 2) ^ r := by apply pow_pos; linarith
      simpa [hr0.ne'] using mul_pos (hp ((a + b) / 2) (by constructor <;> linarith)) this

/-- **Conjecture 1 holds for every even `r`.** If `f^(r+1)` has no zero on `[a, b]`, then
`P_b - P_a` has no real root, and at least one pair of conjugate roots `z`, `conj z` has its real
part strictly between `a` and `b`. -/
theorem conjecture1_even (hr : Even r) (hr0 : 0 < r) (ha : 0 < a) (hab : a < b)
    (hf : ContDiffOn ℝ (r + 1) f (Ioi 0)) (h0 : ∀ t ∈ Icc a b, iteratedDeriv (r + 1) f t ≠ 0) :
    (∀ x : ℝ, (D f r a b).eval x ≠ 0) ∧
    ∃ z : ℂ, aeval z (D f r a b) = 0 ∧ aeval (starRingEnd ℂ z) (D f r a b) = 0 ∧
      z.im ≠ 0 ∧ a < z.re ∧ z.re < b := by
  have hI : Icc a b ⊆ Ioi 0 := fun t ht => ha.trans_le ht.1
  have hc := (continuousOn_iter isOpen_Ioi hf).mono hI
  have key : ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ Icc a b, 0 < σ * (iteratedDeriv (r + 1) f t / r !) := by
    rcases sign_const hc h0 with h | h
    · exact ⟨1, by simp, fun t ht => by rw [one_mul]; exact div_pos (h t ht) (by positivity)⟩
    · refine ⟨-1, by simp, fun t ht => ?_⟩
      have := div_pos (neg_pos.2 (h t ht)) (show (0 : ℝ) < (r ! : ℝ) by positivity)
      rw [neg_div] at this; linarith
  obtain ⟨σ, hσ, hp⟩ := key
  obtain ⟨h1, h2, h3⟩ := even_core (w := fun t => σ * (iteratedDeriv (r + 1) f t / r !)) hab
    (continuousOn_const.mul (hc.div_const _)) hp hr hr0
  have hx : ∀ x, σ * (D f r a b).eval x
      = ∫ t in a..b, σ * (iteratedDeriv (r + 1) f t / r !) * (x - t) ^ r := fun x => by
    rw [eval_D isOpen_Ioi hf hab.le hI, ← integral_const_mul]
    simp only [mul_assoc]
  have hl : σ * (D f r a b).coeff r = ∫ t in a..b, σ * (iteratedDeriv (r + 1) f t / r !) := by
    rw [coeff_D isOpen_Ioi hf hab.le hI, ← integral_const_mul]
  rw [← hl] at h2 h3
  rw [← hx] at h3
  have hne : ∀ x : ℝ, (D f r a b).eval x ≠ 0 := fun x hx0 => by
    have := h1 x
    rw [← hx, hx0, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨hne, ?_⟩
  have hcr : (D f r a b).coeff r ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
  have hdeg : (D f r a b).natDegree = r := le_antisymm natDegree_D_le (le_natDegree_of_ne_zero hcr)
  by_contra! hcon
  have hz : ∀ z : ℂ, aeval z (D f r a b) = 0 → (b - a) / 2 ≤ ‖(((a + b) / 2 : ℝ) : ℂ) - z‖ := by
    intro z hz
    have him : z.im ≠ 0 := fun h => by
      have hzr : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h]
      rw [hzr, ← Complex.coe_algebraMap, aeval_algebraMap_apply, Complex.coe_algebraMap,
        Complex.ofReal_eq_zero] at hz
      exact hne _ (by simpa using hz)
    have hcj : aeval (starRingEnd ℂ z) (D f r a b) = 0 := by rw [aeval_conj, hz, map_zero]
    have h4 := hcon z hz hcj him
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re]
    by_cases h5 : a < z.re
    · rw [le_abs]; right; linarith [h4 h5]
    · rw [le_abs]; left; linarith
  have h5 := norm_eval_ge hdeg _ (by linarith) hz
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, Complex.coe_algebraMap,
    Complex.norm_real, Real.norm_eq_abs, coe_aeval_eq_eval] at h5
  have h6 := h3.trans_le (mul_le_mul_of_nonneg_right (le_abs_self _)
    (pow_nonneg (by linarith : (0 : ℝ) ≤ (b - a) / 2) r))
  rw [abs_mul, hσ, one_mul] at h6
  have h7 := h6.trans_le h5
  have h8 := h1 ((a + b) / 2)
  rw [← hx] at h8
  rw [← abs_of_pos h8, abs_mul, hσ, one_mul] at h7
  exact lt_irrefl _ h7

/-! ## Conjecture 1 for odd `r ≥ 5` -/

/-! ### The sums of the reciprocals of the roots and of their squares -/

lemma prod_one_sub (s : Multiset ℂ) :
    (s.map fun w => 1 - C w * X).prod.coeff 0 = 1 ∧
    (s.map fun w => 1 - C w * X).prod.coeff 1 = -s.sum ∧
    2 * (s.map fun w => 1 - C w * X).prod.coeff 2 = s.sum ^ 2 - (s.map fun w => w ^ 2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons w s ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    set q := (s.map fun w => 1 - C w * X).prod
    have e : (1 - C w * X) * q = q - C w * (X * q) := by ring
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · simp [h0]
    · rw [coeff_sub, coeff_C_mul, coeff_X_mul, h0, h1]; ring
    · rw [coeff_sub, coeff_C_mul, coeff_X_mul, h1, mul_sub, h2]; ring

/-- If `Q(0) ≠ 0`, the coefficients of `Q` give the sum of the reciprocals of the roots and the sum
of their squares. -/
lemma power_sums {Q : ℂ[X]} (h : Q.coeff 0 ≠ 0) :
    Q.coeff 1 = -(Q.coeff 0 * (Q.roots.map fun z => z⁻¹).sum) ∧
    2 * Q.coeff 2 = Q.coeff 0 * ((Q.roots.map fun z => z⁻¹).sum ^ 2
      - (Q.roots.map fun z => z⁻¹ ^ 2).sum) := by
  have hQ : Q ≠ 0 := fun h0 => h (by simp [h0])
  have hz : ∀ z ∈ Q.roots, z ≠ 0 := by
    rintro z hz rfl
    have := (mem_roots'.1 hz).2
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at this
    exact h this
  have hm : (Q.roots.map fun z => X - C z) = Q.roots.map fun z => C (-z) * (1 - C z⁻¹ * X) :=
    Multiset.map_congr rfl fun z hz' => by
      have h1 : (C z : ℂ[X]) * C z⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ (hz z hz'), C_1]
      rw [C_neg]; linear_combination (-X : ℂ[X]) * h1
  obtain ⟨k, hk⟩ : ∃ k : ℂ, Q = C k * ((Q.roots.map fun z => z⁻¹).map fun w => 1 - C w * X).prod := by
    refine ⟨Q.leadingCoeff * (Q.roots.map fun z => -z).prod, ?_⟩
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots, hm, Multiset.prod_map_mul]
    rw [Multiset.map_map, C_mul, mul_assoc]
    congr 2
    rw [← Multiset.prod_hom, Multiset.map_map]; rfl
  obtain ⟨h0, h1, h2⟩ := prod_one_sub (Q.roots.map fun z => z⁻¹)
  set q := ((Q.roots.map fun z => z⁻¹).map fun w => 1 - C w * X).prod
  rw [Multiset.map_map] at h2
  have c0 : Q.coeff 0 = k := by conv_lhs => rw [hk, coeff_C_mul, h0, mul_one]
  constructor
  · rw [c0]; conv_lhs => rw [hk, coeff_C_mul, h1]
    ring
  · rw [c0]; conv_lhs => rw [hk, coeff_C_mul, mul_left_comm, h2]
    rfl

lemma sum_re_ge {s : Multiset ℂ} {m : ℝ} (h : ∀ w ∈ s, m ≤ w.re) : s.card * m ≤ s.sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have h1 := ih fun x hx => h x (by simp [hx])
    have h2 := h w (by simp)
    simp only [Multiset.card_cons, Multiset.sum_cons, Complex.add_re]
    push_cast; linarith

/-! ### The inequalities -/

/-- `ζ = 1/z` with `Re z ≤ -α` or `Re z ≥ β` lies in one of two discs. -/
lemma disc {z : ℂ} {α β u v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : 1 ≤ α * u) (hv : 1 ≤ β * v)
    (h : z.re ≤ -α ∨ β ≤ z.re) :
    (z.re / Complex.normSq z ≤ 0 ∧ 1 / Complex.normSq z ≤ -(u * (z.re / Complex.normSq z))) ∨
    (0 ≤ z.re / Complex.normSq z ∧ 1 / Complex.normSq z ≤ v * (z.re / Complex.normSq z)) := by
  have hn : 0 < Complex.normSq z := by
    rw [Complex.normSq_pos]; rintro rfl; rcases h with h | h <;> simp at h <;> linarith
  have hu0 : 0 < u := by by_contra! h0; nlinarith
  have hv0 : 0 < v := by by_contra! h0; nlinarith
  rcases h with h | h
  · refine Or.inl ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le, ?_⟩
    rw [show -(u * (z.re / Complex.normSq z)) = -(u * z.re) / Complex.normSq z by ring]
    gcongr; nlinarith
  · refine Or.inr ⟨div_nonneg (by linarith) hn.le, ?_⟩
    rw [show v * (z.re / Complex.normSq z) = v * z.re / Complex.normSq z by ring]
    gcongr; nlinarith

/-- The data of the proof: normalised moments. -/
structure Mom (u v p q R S : ℝ) : Prop where
  hu : 0 < u
  hv : 0 < v
  hp : v ^ 2 ≤ p
  hq : u ^ 2 ≤ q
  hR : p ^ 2 ≤ v * R
  hS : q ^ 2 ≤ u * S

lemma Mom.swap {u v p q R S : ℝ} (h : Mom u v p q R S) : Mom v u q p S R :=
  ⟨h.hv, h.hu, h.hq, h.hp, h.hS, h.hR⟩

/-- `(u+v)(R+S) ≥ p² + q² + A + B` with `A = (u/v)p²`, `B = (v/u)q²`. -/
lemma Mom.split {u v p q R S : ℝ} (h : Mom u v p q R S) : ∃ A B : ℝ,
    p ^ 2 + q ^ 2 + A + B ≤ (u + v) * (R + S) ∧ u * v * p ≤ A ∧ u * v * q ≤ B := by
  obtain ⟨hu, hv, hp, hq, hR, hS⟩ := h
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  refine ⟨u * p ^ 2 / v, v * q ^ 2 / u, ?_, ?_, ?_⟩
  · have h1 : u * p ^ 2 / v ≤ u * R := by rw [div_le_iff₀ hv]; nlinarith
    have h2 : v * q ^ 2 / u ≤ v * S := by rw [div_le_iff₀ hu]; nlinarith
    linarith
  · rw [le_div_iff₀ hv]; nlinarith [mul_le_mul_of_nonneg_left hp (mul_pos hu hp0).le]
  · rw [le_div_iff₀ hu]; nlinarith [mul_le_mul_of_nonneg_left hq (mul_pos hv hq0).le]

/-- `r ≥ 7`: the sum of the squares of the reciprocals is too negative. Here `ρ = r`. -/
lemma upper_seven {u v p q R S ρ : ℝ} (h : Mom u v p q R S) (hρ : 7 ≤ ρ) :
    ((ρ - 1) / 2 * (p - q)) ^ 2 - (ρ - 1) * (ρ - 2) / 3 * ((u + v) * (R + S))
      < -((ρ - 1) * (max u v ^ 2 / 8)) * (u + v) ^ 2 := by
  obtain ⟨A, B, h1, h2, h3⟩ := h.split
  obtain ⟨hu, hv, hp, hq, -, -⟩ := h
  have huv := mul_pos hu hv
  have e1 : u * v * v ^ 2 ≤ A := (mul_le_mul_of_nonneg_left hp huv.le).trans h2
  have e2 : u * v * u ^ 2 ≤ B := (mul_le_mul_of_nonneg_left hq huv.le).trans h3
  have e3 : (v ^ 2) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
  have e4 : (u ^ 2) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
  have e5 : v ^ 2 * u ^ 2 ≤ p * q := mul_le_mul hp hq (by positivity) ((by positivity : (0:ℝ) ≤ v^2).trans hp)
  have hM : max u v ^ 2 ≤ u ^ 2 + v ^ 2 := by
    rcases max_choice u v with h | h <;> rw [h] <;> nlinarith
  -- without the factor `ρ - 1`
  have k1 : (ρ - 2) / 3 * (p ^ 2 + q ^ 2 + A + B) ≤ (ρ - 2) / 3 * ((u + v) * (R + S)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have k2 : max u v ^ 2 / 8 * (u + v) ^ 2 ≤ (u ^ 2 + v ^ 2) / 8 * (u + v) ^ 2 := by gcongr
  have k3 : (ρ - 1) / 4 * (p - q) ^ 2 - (ρ - 2) / 3 * (p ^ 2 + q ^ 2 + A + B)
      < -((u ^ 2 + v ^ 2) / 8 * (u + v) ^ 2) := by
    have m1 : (ρ - 5) / 12 * (v ^ 4 + u ^ 4) ≤ (ρ - 5) / 12 * (p ^ 2 + q ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have m2 : (ρ - 1) / 2 * (v ^ 2 * u ^ 2) ≤ (ρ - 1) / 2 * (p * q) :=
      mul_le_mul_of_nonneg_left e5 (by linarith)
    have m3 : (ρ - 2) / 3 * (u * v * v ^ 2 + u * v * u ^ 2) ≤ (ρ - 2) / 3 * (A + B) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have n1 : 1 / 6 * (v ^ 4 + u ^ 4) ≤ (ρ - 5) / 12 * (v ^ 4 + u ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have n2 : 3 * (v ^ 2 * u ^ 2) ≤ (ρ - 1) / 2 * (v ^ 2 * u ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have n3 : 5 / 3 * (u * v * v ^ 2 + u * v * u ^ 2) ≤ (ρ - 2) / 3 * (u * v * v ^ 2 + u * v * u ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have n4 : 0 < u ^ 4 + v ^ 4 := by positivity
    have n5 : 0 < u * v * v ^ 2 + u * v * u ^ 2 := by positivity
    have n6 : 0 < v ^ 2 * u ^ 2 := by positivity
    nlinarith
  have k4 := mul_lt_mul_of_pos_left (show (ρ - 1) / 4 * (p - q) ^ 2 - (ρ - 2) / 3 * ((u + v) * (R + S))
      < -(max u v ^ 2 / 8 * (u + v) ^ 2) by linarith) (show 0 < ρ - 1 by linarith)
  linarith

/-- `r = 5`, both pairs on the left. -/
lemma five_left {u v p q R S x y m n : ℝ} (h : Mom u v p q R S)
    (e1 : (x + y) * (u + v) = p - q) (e2 : (m + n + 4 * x * y) * (u + v) = 2 * (R + S))
    (hm : m ≤ -(u * x)) (hn : n ≤ -(u * y)) : False := by
  obtain ⟨A, B, h1, h2, h3⟩ := h.split
  obtain ⟨hu, hv, hp, hq, -, -⟩ := h
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have k1 : m + n + 4 * x * y ≤ (x + y) ^ 2 - u * (x + y) := by nlinarith [sq_nonneg (x - y)]
  have k2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg (u + v))
  have k3 : ((x + y) ^ 2 - u * (x + y)) * (u + v) ^ 2 = (p - q) ^ 2 - u * (u + v) * (p - q) := by
    rw [← e1]; ring
  have k4 : (m + n + 4 * x * y) * (u + v) ^ 2 = 2 * ((u + v) * (R + S)) := by
    linear_combination (u + v) * e2
  have k5 : u ^ 2 * q ≤ q * q := mul_le_mul_of_nonneg_right hq hq0.le
  have k6 := mul_pos hp0 hq0
  have k7 : 0 < u * v * p := by positivity
  have k8 : 0 < u * v * q := by positivity
  have k9 : 0 < u ^ 2 * p := by positivity
  nlinarith

/-- `r = 5`, one pair on each side. -/
lemma five_mid {u v p q R S x y m n : ℝ} (h : Mom u v p q R S)
    (e1 : (x + y) * (u + v) = p - q) (e2 : (m + n + 4 * x * y) * (u + v) = 2 * (R + S))
    (hm : m ≤ -(u * x)) (hn : n ≤ v * y) : False := by
  obtain ⟨A, B, h1, h2, h3⟩ := h.split
  obtain ⟨hu, hv, hp, hq, -, -⟩ := h
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have k1 : m + n + 4 * x * y ≤ (x + y) ^ 2 + (v - u) / 2 * (x + y) + (u + v) ^ 2 / 16 := by
    nlinarith [sq_nonneg (y - x - (u + v) / 4)]
  have k2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg (u + v))
  have k3 : ((x + y) ^ 2 + (v - u) / 2 * (x + y) + (u + v) ^ 2 / 16) * (u + v) ^ 2
      = (p - q) ^ 2 + (v - u) / 2 * (u + v) * (p - q) + (u + v) ^ 4 / 16 := by
    rw [← e1]; ring
  have k4 : (m + n + 4 * x * y) * (u + v) ^ 2 = 2 * ((u + v) * (R + S)) := by
    linear_combination (u + v) * e2
  have k5 : u ^ 2 * q ≤ q * q := mul_le_mul_of_nonneg_right hq hq0.le
  have k6 : v ^ 2 * p ≤ p * p := mul_le_mul_of_nonneg_right hp hp0.le
  have c : 0 < u ^ 2 + 4 * u * v + v ^ 2 := by positivity
  have k7 := mul_le_mul_of_nonneg_left hp c.le
  have k8 := mul_le_mul_of_nonneg_left hq c.le
  have k9 : v ^ 2 * u ^ 2 ≤ p * q := mul_le_mul hp hq (by positivity) hp0.le
  have k10 : 0 < (u + v) ^ 4 := by positivity
  nlinarith

/-! ### Some pair is inside -/

lemma aeval_real (x : ℝ) (Q : ℝ[X]) : aeval (x : ℂ) Q = ((Q.eval x : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]

lemma normSq_eq (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]; ring

/-- A real quadratic factor for a nonreal root. -/
lemma split_quad {Q : ℝ[X]} {z : ℂ} (hz : aeval z Q = 0) (hi : z.im ≠ 0) :
    ∃ Q2 : ℝ[X], Q = (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)) * Q2 := by
  obtain ⟨Q2, h⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero Q hz hi
  exact ⟨Q2, by rw [h, Complex.normSq_eq_norm_sq]⟩

lemma natDegree_quad (s m : ℝ) : (X ^ 2 - C s * X + C m : ℝ[X]).natDegree = 2 := by
  compute_degree!

lemma coeff_quartic (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4).coeff 0 = c₀ ∧
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4).coeff 1 = c₁ ∧
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4).coeff 2 = c₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X, coeff_C, coeff_X_pow]

/-- The heart of the proof. `Q` is `E(x)/x` after moving the real root of `E` to `0`. -/
lemma core {r : ℕ} (h57 : r = 5 ∨ 7 ≤ r) {Q : ℝ[X]} (hd : Q.natDegree + 1 = r)
    {A u v p q R S α β : ℝ} (hA : A ≠ 0) (h : Mom u v p q R S) (hα : 0 < α) (hβ : 0 < β)
    (hu : 1 ≤ α * u) (hv : 1 ≤ β * v) (c0 : Q.coeff 0 = A * (r * (u + v)))
    (c1 : Q.coeff 1 = -(A * (r * (r - 1) / 2 * (p - q))))
    (c2 : Q.coeff 2 = A * (r * (r - 1) * (r - 2) / 6 * (R + S)))
    (hreal : ∀ x : ℝ, Q.eval x ≠ 0) :
    ∃ z : ℂ, aeval z Q = 0 ∧ z.im ≠ 0 ∧ -α < z.re ∧ z.re < β := by
  have him : ∀ z : ℂ, aeval z Q = 0 → z.im ≠ 0 := fun z hz hi => by
    rw [show z = ((z.re : ℝ) : ℂ) by apply Complex.ext <;> simp [hi], aeval_real,
      Complex.ofReal_eq_zero] at hz
    exact hreal _ hz
  by_contra! hcon
  have hout : ∀ z : ℂ, aeval z Q = 0 → z.re ≤ -α ∨ β ≤ z.re := fun z hz => by
    by_cases h1 : -α < z.re
    · exact Or.inr (hcon z hz (him z hz) h1)
    · exact Or.inl (not_lt.1 h1)
  have hw : 0 < u + v := add_pos h.hu h.hv
  have hr0 : (0 : ℝ) < r := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hc0 : Q.coeff 0 ≠ 0 := by rw [c0]; positivity
  rcases h57 with h5 | h7
  · -- `r = 5`: two conjugate pairs
    subst h5
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ Q (by
      rw [degree_eq_natDegree (fun h => hc0 (by simp [h]))]; norm_cast; omega)
    obtain ⟨Q2, h2⟩ := split_quad hy (him y hy)
    have hQ2 : Q2 ≠ 0 := fun h => hc0 (by rw [h2, h]; simp)
    have hq0 : (X ^ 2 - C (2 * y.re) * X + C (Complex.normSq y) : ℝ[X]) ≠ 0 := fun h => by
      have := natDegree_quad (2 * y.re) (Complex.normSq y); rw [h] at this; simp at this
    have d2 : Q2.natDegree = 2 := by
      have := natDegree_mul hq0 hQ2
      rw [← h2, natDegree_quad] at this; omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ Q2 (by
      rw [degree_eq_natDegree hQ2, d2]; norm_num)
    have hzQ : aeval z Q = 0 := by rw [h2, map_mul, hz, mul_zero]
    obtain ⟨Q3, h3⟩ := split_quad hz (him z hzQ)
    have hQ3 : Q3 ≠ 0 := fun h => hQ2 (by rw [h3, h]; simp)
    have hq0' : (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z) : ℝ[X]) ≠ 0 := fun h => by
      have := natDegree_quad (2 * z.re) (Complex.normSq z); rw [h] at this; simp at this
    have d3 : Q3.natDegree = 0 := by
      have := natDegree_mul hq0' hQ3
      rw [← h3, natDegree_quad] at this; omega
    obtain ⟨k, hk⟩ := natDegree_eq_zero.1 d3
    set M := Complex.normSq y with hM
    set N := Complex.normSq z with hN
    have e : Q = C (k * M * N) + C (-(2 * k * (y.re * N + z.re * M))) * X
        + C (k * (M + N + 4 * y.re * z.re)) * X ^ 2 + C (-(2 * k * (y.re + z.re))) * X ^ 3
        + C k * X ^ 4 := by
      rw [h2, h3, ← hk]
      simp only [C_mul, C_add, C_neg, C_ofNat]
      ring
    have e0 : Q.coeff 0 = k * M * N := by rw [e, (coeff_quartic ..).1]
    have e1 : Q.coeff 1 = -(2 * k * (y.re * N + z.re * M)) := by
      rw [e, (coeff_quartic ..).2.1]
    have e2 : Q.coeff 2 = k * (M + N + 4 * y.re * z.re) := by
      rw [e, (coeff_quartic ..).2.2]
    have hM0 : M ≠ 0 := fun h => hc0 (by rw [e0, h]; ring)
    have hN0 : N ≠ 0 := fun h => hc0 (by rw [e0, h]; ring)
    have hk0 : k ≠ 0 := fun h => hc0 (by rw [e0, h]; ring)
    rw [e0] at c0
    rw [e1] at c1
    rw [e2] at c2
    push_cast at c0 c1 c2
    have hkA : A = k * M * N / (5 * (u + v)) := by rw [c0]; field_simp
    have f1 : (y.re / M + z.re / N) * (u + v) = p - q := by
      rw [hkA] at c1; field_simp at c1 ⊢; linarith
    have f2 : (1 / M + 1 / N + 4 * (y.re / M) * (z.re / N)) * (u + v) = 2 * (R + S) := by
      rw [hkA] at c2; field_simp at c2 ⊢; linarith
    have f1' : (z.re / N + y.re / M) * (u + v) = p - q := by rw [← f1]; ring
    have f2' : (1 / N + 1 / M + 4 * (z.re / N) * (y.re / M)) * (u + v) = 2 * (R + S) := by
      rw [← f2]; ring
    rcases disc hα hβ hu hv (hout y hy) with ⟨-, g1⟩ | ⟨-, g1⟩ <;>
      rcases disc hα hβ hu hv (hout z hzQ) with ⟨-, g2⟩ | ⟨-, g2⟩
    · exact five_left h f1 f2 g1 g2
    · exact five_mid h f1 f2 g1 g2
    · exact five_mid h f1' f2' g2 g1
    · refine five_left h.swap (x := -(y.re / M)) (y := -(z.re / N)) (m := 1 / M) (n := 1 / N)
        (by linear_combination -f1) (by linear_combination f2) (by linarith) (by linarith)
  · -- `r ≥ 7`: the sum of the squares is enough
    have hρ : (7 : ℝ) ≤ r := by exact_mod_cast h7
    set q' := Q.map (algebraMap ℝ ℂ) with hq'
    have hcf : ∀ j, q'.coeff j = ((Q.coeff j : ℝ) : ℂ) := fun j => by simp [hq']
    obtain ⟨p1, p2⟩ := power_sums (Q := q') (by rw [hcf]; exact_mod_cast hc0)
    rw [hcf, hcf] at p1 p2
    set s1 := (q'.roots.map fun z => z⁻¹).sum
    set s2 := (q'.roots.map fun z => z⁻¹ ^ 2).sum with hs2
    have p3 : ((Q.coeff 0 ^ 2 : ℝ) : ℂ) * s2
        = ((Q.coeff 1 ^ 2 - 2 * Q.coeff 0 * Q.coeff 2 : ℝ) : ℂ) := by
      push_cast; rw [p1]; linear_combination (Q.coeff 0 : ℂ) * p2
    have p4 := congrArg Complex.re p3
    rw [Complex.re_ofReal_mul, Complex.ofReal_re] at p4
    have hcard : (q'.roots.card : ℝ) = r - 1 := by
      rw [← (splits_map Q).natDegree_eq_card_roots, natDegree_map, ← hd]; push_cast; ring
    have p5 : ((r : ℝ) - 1) * -(max u v ^ 2 / 8) ≤ s2.re := by
      rw [← hcard, hs2, ← Multiset.card_map (fun z : ℂ => z⁻¹ ^ 2)]
      refine sum_re_ge fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
      have hz' : aeval z Q = 0 := by
        have := (mem_roots'.1 hz).2
        simpa [hq', aeval_def, eval_map, IsRoot] using this
      have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 fun h => him z hz' (by simp [h])
      have hre : (z⁻¹ ^ 2).re = 2 * (z.re / Complex.normSq z) ^ 2 - 1 / Complex.normSq z := by
        rw [pow_two, Complex.mul_re, Complex.inv_re, Complex.inv_im]
        have := normSq_eq z
        field_simp
        linear_combination this
      rw [hre]
      have hu' := h.hu
      have hv' := h.hv
      have m1 : u ^ 2 ≤ max u v ^ 2 := pow_le_pow_left₀ hu'.le (le_max_left _ _) 2
      have m2 : v ^ 2 ≤ max u v ^ 2 := pow_le_pow_left₀ hv'.le (le_max_right _ _) 2
      rcases disc hα hβ hu hv (hout z hz') with ⟨-, g⟩ | ⟨-, g⟩
      · nlinarith [sq_nonneg (4 * (z.re / Complex.normSq z) + u)]
      · nlinarith [sq_nonneg (4 * (z.re / Complex.normSq z) - v)]
    have p6 := upper_seven h hρ
    have p7 : Q.coeff 1 ^ 2 - 2 * Q.coeff 0 * Q.coeff 2 = (A * r) ^ 2 *
        (((r - 1) / 2 * (p - q)) ^ 2 - (r - 1) * (r - 2) / 3 * ((u + v) * (R + S))) := by
      rw [c0, c1, c2]; ring
    have hAr : 0 < (A * r) ^ 2 := by positivity
    have p8 := mul_lt_mul_of_pos_left p6 hAr
    rw [← p7, ← p4, c0] at p8
    have p9 := mul_le_mul_of_nonneg_left p5 (sq_nonneg (A * (r * (u + v))))
    nlinarith

/-! ### The moments -/

section moments
variable {w g : ℝ → ℝ} {c d L : ℝ}

/-- `∫_c^d w g^j`. -/
def wm (w g : ℝ → ℝ) (c d : ℝ) (j : ℕ) : ℝ := ∫ t in c..d, w t * g t ^ j

lemma wm_int (hcd : c ≤ d) (hw : ContinuousOn w (Icc c d)) (hg : Continuous g) (j : ℕ) :
    IntervalIntegrable (fun t => w t * g t ^ j) MeasureTheory.volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hcd]
  exact hw.mul (by fun_prop)

lemma wm_pos (hcd : c < d) (hw : ContinuousOn w (Icc c d)) (hp : ∀ t ∈ Icc c d, 0 < w t)
    (hg : Continuous g) (h0 : ∀ t ∈ Icc c d, 0 ≤ g t) (h1 : ∃ t ∈ Icc c d, 0 < g t) (j : ℕ) :
    0 < wm w g c d j := by
  obtain ⟨t, ht, h1⟩ := h1
  exact integral_pos hcd (hw.mul (by fun_prop)) (fun t ht => mul_nonneg
    (hp t (Ioc_subset_Icc_self ht)).le (pow_nonneg (h0 t (Ioc_subset_Icc_self ht)) _))
    ⟨t, ht, mul_pos (hp t ht) (pow_pos h1 _)⟩

lemma wm_le (hcd : c ≤ d) (hw : ContinuousOn w (Icc c d)) (hp : ∀ t ∈ Icc c d, 0 < w t)
    (hg : Continuous g) (h0 : ∀ t ∈ Icc c d, 0 ≤ g t) (hL : ∀ t ∈ Icc c d, g t ≤ L) (j : ℕ) :
    wm w g c d (j + 1) ≤ L * wm w g c d j := by
  rw [wm, wm, ← integral_const_mul]
  refine integral_mono_on hcd (wm_int hcd hw hg _) ((wm_int hcd hw hg _).const_mul _) fun t ht => ?_
  rw [pow_succ']
  have := mul_le_mul_of_nonneg_right (hL t ht) (mul_nonneg (hp t ht).le (pow_nonneg (h0 t ht) j))
  linarith

/-- The inequality of Cauchy and Schwarz for the moments. -/
lemma wm_sq (hcd : c ≤ d) (hw : ContinuousOn w (Icc c d)) (hp : ∀ t ∈ Icc c d, 0 < w t)
    (hg : Continuous g) (h0 : ∀ t ∈ Icc c d, 0 ≤ g t) (j : ℕ) (hj : 0 < wm w g c d j) :
    wm w g c d (j + 1) ^ 2 ≤ wm w g c d j * wm w g c d (j + 2) := by
  set x := wm w g c d (j + 1) / wm w g c d j with hx
  have h1 : 0 ≤ ∫ t in c..d, w t * g t ^ j * (g t - x) ^ 2 :=
    integral_nonneg hcd fun t ht =>
      mul_nonneg (mul_nonneg (hp t ht).le (pow_nonneg (h0 t ht) _)) (sq_nonneg _)
  have h2 : ∫ t in c..d, w t * g t ^ j * (g t - x) ^ 2
      = wm w g c d (j + 2) - 2 * x * wm w g c d (j + 1) + x ^ 2 * wm w g c d j := by
    simp only [wm]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (wm_int hcd hw hg _)
      ((wm_int hcd hw hg _).const_mul _), ← integral_add ((wm_int hcd hw hg _).sub
      ((wm_int hcd hw hg _).const_mul _)) ((wm_int hcd hw hg _).const_mul _)]
    congr 1; ext t; ring
  rw [h2] at h1
  have h3 := mul_nonneg hj.le h1
  have h4 : x * wm w g c d j = wm w g c d (j + 1) := by rw [hx]; field_simp
  have h5 : wm w g c d j * (wm w g c d (j + 2) - 2 * x * wm w g c d (j + 1) + x ^ 2 * wm w g c d j)
      = wm w g c d j * wm w g c d (j + 2) - wm w g c d (j + 1) ^ 2 := by
    linear_combination (x * wm w g c d j - wm w g c d (j + 1)) * h4
  linarith

end moments

lemma odd_core {w : ℝ → ℝ} (hab : a < b) (hw : ContinuousOn w (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < w t) (hr : Odd r) (h5 : 5 ≤ r) {F : ℝ[X]} (hd : F.natDegree = r)
    (hF : ∀ x, F.eval x = ∫ t in a..b, w t * (x - t) ^ r) :
    (∃ x₀, a < x₀ ∧ x₀ < b ∧ ∀ x, F.eval x = 0 ↔ x = x₀) ∧
    ∃ z : ℂ, aeval z F = 0 ∧ z.im ≠ 0 ∧ a < z.re ∧ z.re < b := by
  have hint : ∀ x, IntervalIntegrable (fun t => w t * (x - t) ^ r) MeasureTheory.volume a b :=
    fun x => wm_int hab.le hw (g := fun t => x - t) (by fun_prop) r
  -- the real root
  have hmono : StrictMono fun x => F.eval x := fun x y hxy => by
    simp only [hF]
    refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab (hw.mul (by fun_prop))
      (hw.mul (by fun_prop)) (fun t ht => ?_) ⟨a, by simp [hab.le], ?_⟩
    · exact mul_le_mul_of_nonneg_left (hr.strictMono_pow.monotone (by linarith))
        (hp t (Ioc_subset_Icc_self ht)).le
    · exact mul_lt_mul_of_pos_left (hr.strictMono_pow (by linarith)) (hp a (by simp [hab.le]))
  have hb : 0 < F.eval b := by
    rw [hF]
    exact wm_pos (g := fun t => b - t) hab hw hp (by fun_prop) (fun t ht => by linarith [ht.2])
      ⟨a, by simp [hab.le], by linarith⟩ r
  have ha' : F.eval a < 0 := by
    rw [hF, ← neg_pos, ← intervalIntegral.integral_neg]
    have := wm_pos (g := fun t => t - a) hab hw hp (by fun_prop) (fun t ht => by linarith [ht.1])
      ⟨b, by simp [hab.le], by linarith⟩ r
    refine this.trans_eq (integral_congr fun t _ => ?_)
    simp only
    rw [show a - t = -(t - a) by ring, hr.neg_pow]; ring
  obtain ⟨x₀, hx₀, h0⟩ := intermediate_value_Ioo hab.le F.continuous.continuousOn ⟨ha', hb⟩
  simp only at h0
  have hroot : ∀ x, F.eval x = 0 ↔ x = x₀ := fun x =>
    ⟨fun h => hmono.injective (by simp only [h, h0]), fun h => by rw [h, h0]⟩
  refine ⟨⟨x₀, hx₀.1, hx₀.2, hroot⟩, ?_⟩
  -- the moments on both sides of `x₀`
  have sR : Icc x₀ b ⊆ Icc a b := Icc_subset_Icc_left hx₀.1.le
  have sL : Icc a x₀ ⊆ Icc a b := Icc_subset_Icc_right hx₀.2.le
  set R := wm w (fun t => t - x₀) x₀ b with hR
  set L := wm w (fun t => x₀ - t) a x₀ with hL
  have wR := hw.mono sR
  have wL := hw.mono sL
  have R0 : ∀ j, 0 < R j := wm_pos hx₀.2 wR (fun t ht => hp t (sR ht)) (by fun_prop)
    (fun t ht => by linarith [ht.1]) ⟨b, by simp [hx₀.2.le], by linarith [hx₀.2]⟩
  have L0 : ∀ j, 0 < L j := wm_pos hx₀.1 wL (fun t ht => hp t (sL ht)) (by fun_prop)
    (fun t ht => by linarith [ht.2]) ⟨a, by simp [hx₀.1.le], by linarith [hx₀.1]⟩
  have R1 : ∀ j, R (j + 1) ≤ (b - x₀) * R j := wm_le hx₀.2.le wR (fun t ht => hp t (sR ht))
    (by fun_prop) (fun t ht => by linarith [ht.1]) (fun t ht => by linarith [ht.2])
  have L1 : ∀ j, L (j + 1) ≤ (x₀ - a) * L j := wm_le hx₀.1.le wL (fun t ht => hp t (sL ht))
    (by fun_prop) (fun t ht => by linarith [ht.2]) (fun t ht => by linarith [ht.1])
  have R2 : ∀ j, R (j + 1) ^ 2 ≤ R j * R (j + 2) := fun j => wm_sq hx₀.2.le wR
    (fun t ht => hp t (sR ht)) (by fun_prop) (fun t ht => by linarith [ht.1]) j (R0 j)
  have L2 : ∀ j, L (j + 1) ^ 2 ≤ L j * L (j + 2) := fun j => wm_sq hx₀.1.le wL
    (fun t ht => hp t (sL ht)) (by fun_prop) (fun t ht => by linarith [ht.2]) j (L0 j)
  -- the coefficients at `x₀`
  have hN : ∀ j, wm w (fun t => x₀ - t) a b j = L j + (-1) ^ j * R j := fun j => by
    have i := wm_int hab.le hw (g := fun t => x₀ - t) (by fun_prop) j
    rw [wm, ← integral_add_adjacent_intervals (b := x₀)
      (wm_int hx₀.1.le wL (g := fun t => x₀ - t) (by fun_prop) j)
      (wm_int hx₀.2.le wR (g := fun t => x₀ - t) (by fun_prop) j), hL, hR, wm, wm,
      ← integral_const_mul]
    congr 2; ext t
    rw [show x₀ - t = -1 * (t - x₀) by ring, mul_pow]; ring
  have hsum : F.comp (X + C x₀) = ∑ m ∈ range (r + 1),
      C (r.choose m * wm w (fun t => x₀ - t) a b (r - m)) * X ^ m := by
    apply Polynomial.funext
    intro y
    rw [eval_comp, hF, eval_finsetSum]
    have e1 : ∫ t in a..b, w t * ((X + C x₀).eval y - t) ^ r
        = ∫ t in a..b, ∑ m ∈ range (r + 1), r.choose m * y ^ m * (w t * (x₀ - t) ^ (r - m)) := by
      refine integral_congr fun t _ => ?_
      simp only [eval_add, eval_X, eval_C]
      rw [show y + x₀ - t = y + (x₀ - t) by ring, add_pow, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e1, integral_finsetSum fun k _ =>
      (wm_int hab.le hw (g := fun t => x₀ - t) (by fun_prop) (r - k)).const_mul _]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    simp [wm]; ring
  have hcoef : ∀ m ≤ r, (F.comp (X + C x₀)).coeff m
      = r.choose m * wm w (fun t => x₀ - t) a b (r - m) := fun m hm => by
    rw [hsum, finsetSum_coeff, sum_eq_single m]
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    · intro k _ hk; rw [coeff_C_mul, coeff_X_pow, if_neg hk.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  set G := F.comp (X + C x₀) with hG
  obtain ⟨n, hn⟩ : ∃ n, r = n + 3 := ⟨r - 3, by omega⟩
  have hev : Even n := by
    rw [hn] at hr; by_contra h; rw [Nat.not_even_iff_odd] at h
    exact absurd (h.add_odd (by decide : Odd 3)) (Nat.not_even_iff_odd.2 hr)
  have s0 : (-1 : ℝ) ^ n = 1 := hev.neg_one_pow
  have G0 : G.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, hG, eval_comp]; simpa using h0
  have hLR : L (n + 3) = R (n + 3) := by
    have := hcoef 0 (by omega)
    rw [G0, hN, hn] at this
    simp [pow_succ, s0] at this
    linarith
  have G1 : G.coeff 1 = r * (L (n + 2) + R (n + 2)) := by
    rw [hcoef 1 (by omega), hN, show r - 1 = n + 2 by omega]
    simp [pow_succ, s0]
  have ch2 : (r.choose 2 : ℝ) * 2 = r * (r - 1) := by
    have := Nat.choose_succ_right_eq r 1
    rw [Nat.choose_one_right] at this
    have h1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h1]; exact_mod_cast this
  have ch3 : (r.choose 3 : ℝ) * 3 = r.choose 2 * (r - 2) := by
    have := Nat.choose_succ_right_eq r 2
    have h1 : ((r - 2 : ℕ) : ℝ) = r - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h1]; exact_mod_cast this
  have G2 : G.coeff 2 = -(r * (r - 1) / 2 * (R (n + 1) - L (n + 1))) := by
    rw [hcoef 2 (by omega), hN, show r - 2 = n + 1 by omega]
    simp only [pow_succ, s0]
    linear_combination (L (n + 1) - R (n + 1)) / 2 * ch2
  have G3 : G.coeff 3 = r * (r - 1) * (r - 2) / 6 * (R n + L n) := by
    rw [hcoef 3 (by omega), hN, show r - 3 = n by omega, s0]
    linear_combination (L n + R n) / 3 * ch3 + (L n + R n) * (r - 2) / 6 * ch2
  -- divide by `X`
  have hX : G = X * G.divX := by
    conv_lhs => rw [← X_mul_divX_add G, G0, C_0, add_zero]
  have hGd : G.natDegree = r := by rw [hG, natDegree_comp, natDegree_X_add_C, mul_one, hd]
  have T := R0 (n + 3)
  obtain ⟨z, hz, hi, h1, h2⟩ := core (r := r) (Q := G.divX) (by rcases hr with ⟨k, hk⟩; omega)
    (by rw [natDegree_divX_eq_natDegree_tsub_one, hGd]; omega)
    (A := R (n + 3)) (u := L (n + 2) / R (n + 3)) (v := R (n + 2) / R (n + 3))
    (p := R (n + 1) / R (n + 3)) (q := L (n + 1) / R (n + 3)) (R := R n / R (n + 3))
    (S := L n / R (n + 3)) (α := x₀ - a) (β := b - x₀) T.ne'
    { hu := div_pos (L0 _) T
      hv := div_pos (R0 _) T
      hp := by
        rw [div_pow, div_le_div_iff₀ (by positivity) T]
        have := R2 (n + 1); nlinarith
      hq := by
        rw [div_pow, div_le_div_iff₀ (by positivity) T]
        have := L2 (n + 1); rw [hLR] at this; nlinarith
      hR := by
        rw [div_pow, div_mul_div_comm, ← pow_two]
        have := R2 n; gcongr; linarith
      hS := by
        rw [div_pow, div_mul_div_comm, ← pow_two]
        have := L2 n; gcongr; linarith }
    (by linarith [hx₀.1]) (by linarith [hx₀.2])
    (by rw [← mul_div_assoc, le_div_iff₀ T, one_mul, ← hLR]; exact L1 _)
    (by rw [← mul_div_assoc, le_div_iff₀ T, one_mul]; exact R1 _)
    (by rw [coeff_divX, G1]; field_simp)
    (by rw [coeff_divX, G2]; field_simp)
    (by rw [coeff_divX, G3]; field_simp)
    (fun x hx => by
      have h3 : G.eval x = 0 := by rw [hX, eval_mul, hx, mul_zero]
      rw [hG, eval_comp] at h3
      have h4 : x = 0 := by
        have := (hroot _).1 h3
        simpa using this
      rw [h4, ← coeff_zero_eq_eval_zero, coeff_divX, G1] at hx
      have : 0 < (r : ℝ) * (L (n + 2) + R (n + 2)) :=
        mul_pos (by exact_mod_cast (by omega : 0 < r)) (add_pos (L0 _) (R0 _))
      exact this.ne' hx)
  refine ⟨z + x₀, ?_, by simpa using hi, by simp; linarith, by simp; linarith⟩
  have h3 : aeval z G = 0 := by rw [hX, map_mul, hz, mul_zero]
  simpa [hG, aeval_comp] using h3

/-- **Conjecture 1 holds for every odd `r ≥ 5`.** If `f^(r+1)` has no zero on `[a, b]`, then
`P_b - P_a` has exactly one real root, it lies in `(a, b)`, and at least one pair of conjugate
nonreal roots `z`, `conj z` has its real part strictly between `a` and `b`. -/
theorem conjecture1_odd (hr : Odd r) (h5 : 5 ≤ r) (ha : 0 < a) (hab : a < b)
    (hf : ContDiffOn ℝ (r + 1) f (Ioi 0)) (h0 : ∀ t ∈ Icc a b, iteratedDeriv (r + 1) f t ≠ 0) :
    (∃ x₀, a < x₀ ∧ x₀ < b ∧ ∀ x : ℝ, (D f r a b).eval x = 0 ↔ x = x₀) ∧
    ∃ z : ℂ, aeval z (D f r a b) = 0 ∧ aeval (starRingEnd ℂ z) (D f r a b) = 0 ∧
      z.im ≠ 0 ∧ a < z.re ∧ z.re < b := by
  have hI : Icc a b ⊆ Ioi 0 := fun t ht => ha.trans_le ht.1
  have hc := (continuousOn_iter isOpen_Ioi hf).mono hI
  obtain ⟨σ, hσ, hp⟩ : ∃ σ : ℝ, σ ≠ 0 ∧
      ∀ t ∈ Icc a b, 0 < σ * (iteratedDeriv (r + 1) f t / r !) := by
    rcases sign_const hc h0 with h | h
    · exact ⟨1, one_ne_zero, fun t ht => by rw [one_mul]; exact div_pos (h t ht) (by positivity)⟩
    · refine ⟨-1, by norm_num, fun t ht => ?_⟩
      have := div_pos (neg_pos.2 (h t ht)) (show (0 : ℝ) < (r ! : ℝ) by positivity)
      rw [neg_div] at this; linarith
  have hw : ContinuousOn (fun t => σ * (iteratedDeriv (r + 1) f t / r !)) (Icc a b) :=
    continuousOn_const.mul (hc.div_const _)
  have hcr : (D f r a b).coeff r ≠ 0 := fun h => by
    have h1 : 0 < ∫ t in a..b, σ * (iteratedDeriv (r + 1) f t / r !) :=
      integral_pos hab hw (fun t ht => (hp t (Ioc_subset_Icc_self ht)).le)
        ⟨a, by simp [hab.le], hp a (by simp [hab.le])⟩
    rw [integral_const_mul, ← coeff_D isOpen_Ioi hf hab.le hI, h, mul_zero] at h1
    exact lt_irrefl _ h1
  have hdeg : (D f r a b).natDegree = r := le_antisymm natDegree_D_le (le_natDegree_of_ne_zero hcr)
  obtain ⟨⟨x₀, h1, h2, h3⟩, z, hz, hi, h4, h5⟩ := odd_core hab hw hp hr h5
    (F := C σ * D f r a b) (by rw [natDegree_C_mul hσ, hdeg]) (fun x => by
      rw [eval_mul, eval_C, eval_D isOpen_Ioi hf hab.le hI, ← integral_const_mul]
      simp only [mul_assoc])
  have hz' : aeval z (D f r a b) = 0 := by simpa [hσ] using hz
  exact ⟨⟨x₀, h1, h2, fun x => by rw [← h3 x, eval_mul, eval_C, mul_eq_zero, or_iff_right hσ]⟩,
    z, hz', by rw [aeval_conj, hz', map_zero], hi, h4, h5⟩

/-- **Conjecture 1** for every order `r ≥ 2` except `r = 3`. The conjecture was made for `r > 3`. -/
theorem conjecture1 (hr : 2 ≤ r) (hr3 : r ≠ 3) (ha : 0 < a) (hab : a < b)
    (hf : ContDiffOn ℝ (r + 1) f (Ioi 0)) (h0 : ∀ t ∈ Icc a b, iteratedDeriv (r + 1) f t ≠ 0) :
    ∃ z : ℂ, aeval z (D f r a b) = 0 ∧ aeval (starRingEnd ℂ z) (D f r a b) = 0 ∧
      z.im ≠ 0 ∧ a < z.re ∧ z.re < b := by
  rcases Nat.even_or_odd r with h | h
  · exact (conjecture1_even h (by omega) ha hab hf h0).2
  · exact (conjecture1_odd h (by rcases h with ⟨k, hk⟩; omega) ha hab hf h0).2

/-! ### `r = 3`: the example of the paper, `f(x) = x^(3/2)`, `a = 1`, `b = 36` -/

lemma iter_rpow (k : ℕ) (x : ℝ) : iteratedDeriv k (fun x : ℝ => x ^ (3 / 2 : ℝ)) x
    = (descPochhammer ℝ k).eval (3 / 2) * x ^ (3 / 2 - k : ℝ) := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]

lemma D_rpow : C (3456 / 5) * D (fun x : ℝ => x ^ (3 / 2 : ℝ)) 3 1 36
    = (X - C 6) * (C 43 * X ^ 2 - C 66 * X + C 1548) := by
  have h36 : ∀ y : ℝ, (36 : ℝ) ^ y = 6 ^ (2 * y) := fun y => by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  have e0 : (36 : ℝ) ^ (3 / 2 : ℝ) = 216 := by
    rw [h36, show (2 * (3 / 2) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have e1 : (36 : ℝ) ^ (3 / 2 - 1 : ℝ) = 6 := by
    rw [h36, show (2 * (3 / 2 - 1) : ℝ) = 1 by norm_num, Real.rpow_one]
  have e2 : (36 : ℝ) ^ (3 / 2 - 2 : ℝ) = 1 / 6 := by
    rw [h36, show (2 * (3 / 2 - 2) : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have e3 : (36 : ℝ) ^ (3 / 2 - 3 : ℝ) = 1 / 216 := by
    rw [h36, show (2 * (3 / 2 - 3) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]; norm_num
  apply Polynomial.funext
  intro x
  rw [eval_mul, eval_C, D, eval_sub, eval_P, eval_P]
  simp only [sum_range_succ, range_zero, sum_empty, iter_rpow, Real.one_rpow]
  simp only [descPochhammer_succ_right, descPochhammer_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, sub_zero, e0, e1, e2, e3, Nat.factorial]
  simp
  ring

/-- For `r = 3` the statement of Conjecture 1 is false (A. Horwitz): for `f(x) = x^(3/2)`,
`a = 1`, `b = 36` every nonreal root of `P_b - P_a` has the real part `33/43 < 1`. -/
theorem three_false :
    ContDiffOn ℝ 4 (fun x : ℝ => x ^ (3 / 2 : ℝ)) (Ioi 0) ∧
    (∀ t ∈ Icc (1 : ℝ) 36, iteratedDeriv 4 (fun x : ℝ => x ^ (3 / 2 : ℝ)) t ≠ 0) ∧
    ∀ z : ℂ, aeval z (D (fun x : ℝ => x ^ (3 / 2 : ℝ)) 3 1 36) = 0 → z.im ≠ 0 → z.re = 33 / 43 := by
  refine ⟨fun x hx => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt,
    fun t ht => ?_, fun z hz hi => ?_⟩
  · have ht0 : 0 < t := by linarith [ht.1]
    rw [iter_rpow]
    refine mul_ne_zero ?_ (Real.rpow_pos_of_pos ht0 _).ne'
    simp only [descPochhammer_succ_right, descPochhammer_zero]
    norm_num
  · have h := congrArg (aeval z) D_rpow
    rw [map_mul, hz, mul_zero] at h
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at h
    have h6 : z - ((6 : ℝ) : ℂ) ≠ 0 := fun h => hi (by simpa using congrArg Complex.im h)
    have h2 := congrArg Complex.im ((mul_eq_zero.1 h.symm).resolve_left h6)
    simp [pow_two] at h2
    have h3 : 86 * z.re - 66 = 0 := by
      apply mul_right_cancel₀ hi; linear_combination h2
    linarith

/-- **The full answer to Conjecture 1.** For `r ≥ 2` the statement of Conjecture 1 is true exactly
if `r ≠ 3`. -/
theorem conjecture1_iff (hr : 2 ≤ r) :
    (∀ (f : ℝ → ℝ) (a b : ℝ), 0 < a → a < b → ContDiffOn ℝ (r + 1) f (Ioi 0) →
      (∀ t ∈ Icc a b, iteratedDeriv (r + 1) f t ≠ 0) →
      ∃ z : ℂ, aeval z (D f r a b) = 0 ∧ aeval (starRingEnd ℂ z) (D f r a b) = 0 ∧
        z.im ≠ 0 ∧ a < z.re ∧ z.re < b) ↔ r ≠ 3 := by
  constructor
  · rintro h rfl
    obtain ⟨h1, h2, h3⟩ := three_false
    obtain ⟨z, hz, -, hi, h4, -⟩ := h _ 1 36 one_pos (by norm_num)
      (h1.of_le (by norm_num)) h2
    rw [h3 z hz hi] at h4
    norm_num at h4
  · intro h3 f a b ha hab hf h0
    exact conjecture1 hr h3 ha hab hf h0

/-! ## `r = 2, 3, 4`: all pairs, if `|f^(r+1)|` is log-concave -/

/-- The tail integral. -/
def T (L : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t in u..L, g t

section tails
variable {L : ℝ} {g : ℝ → ℝ}

lemma hasDerivAt_T (hg : Continuous g) (u : ℝ) : HasDerivAt (T L g) (-g u) u :=
  integral_hasDerivAt_left (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

lemma continuous_T (hg : Continuous g) : Continuous (T L g) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_T hg u).continuousAt

lemma T_nonneg (h0 : ∀ u ∈ Icc 0 L, 0 ≤ g u) : ∀ u ∈ Icc 0 L, 0 ≤ T L g u := fun _ hu =>
  integral_nonneg hu.2 fun t ht => h0 t ⟨hu.1.trans ht.1, ht.2⟩

lemma T_pos (hg : Continuous g) (h0 : ∀ u ∈ Ico 0 L, 0 < g u) : ∀ u ∈ Ico 0 L, 0 < T L g u :=
  fun _ hu => intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
    (fun t ht => h0 t ⟨hu.1.trans ht.1.le, ht.2⟩) hu.2

/-- `g / T g` does not decrease on `[0, L)`. -/
def Hz (L : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → g u * T L g v ≤ g v * T L g u

lemma Hz.sq (hg : Continuous g) (h : Hz L g) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ L) :
    g u * T L (T L g) u ≤ T L g u ^ 2 := by
  have h1 : ∫ s in u..L, g u * T L g s ≤ ∫ s in u..L, g s * T L g u :=
    integral_mono_on hu ((continuous_const.mul (continuous_T hg)).intervalIntegrable _ _)
      ((hg.mul continuous_const).intervalIntegrable _ _) fun s hs => h u s h0 hs.1 hs.2
  rw [integral_const_mul, integral_mul_const] at h1
  rw [pow_two]; exact h1

lemma Hz.next (hg : Continuous g) (hp : ∀ u ∈ Ico 0 L, 0 < g u) (h : Hz L g) : Hz L (T L g) := by
  intro u v h0 huv hv
  have hGc := continuous_T (L := L) hg
  rcases hv.eq_or_lt with rfl | hv'
  · simp [T]
  have hGv := T_pos hg hp v ⟨h0.trans huv, hv'⟩
  have hG2v := T_pos hGc (T_pos hg hp) v ⟨h0.trans huv, hv'⟩
  have hsq := h.sq hg (h0.trans huv) hv
  have h1 : ∫ s in u..v, g s * T L (T L g) v ≤ ∫ s in u..v, T L g s * T L g v := by
    refine integral_mono_on huv ((hg.mul continuous_const).intervalIntegrable _ _)
      ((hGc.mul continuous_const).intervalIntegrable _ _) fun s hs => ?_
    have h2 := h s v (h0.trans hs.1) hs.2 hv
    have h3 : 0 ≤ T L g s := (T_pos hg hp s ⟨h0.trans hs.1, hs.2.trans_lt hv'⟩).le
    refine le_of_mul_le_mul_right ?_ hGv
    calc g s * T L (T L g) v * T L g v = (g s * T L g v) * T L (T L g) v := by ring
      _ ≤ (g v * T L g s) * T L (T L g) v := mul_le_mul_of_nonneg_right h2 hG2v.le
      _ = T L g s * (g v * T L (T L g) v) := by ring
      _ ≤ T L g s * T L g v ^ 2 := mul_le_mul_of_nonneg_left hsq h3
      _ = T L g s * T L g v * T L g v := by ring
  rw [integral_mul_const, integral_mul_const] at h1
  have e1 : T L g u = (∫ s in u..v, g s) + T L g v :=
    (integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have e2 : T L (T L g) u = (∫ s in u..v, T L g s) + T L (T L g) v :=
    (integral_add_adjacent_intervals (hGc.intervalIntegrable _ _)
      (hGc.intervalIntegrable _ _)).symm
  rw [e2, e1]; linarith

lemma Hz.of_log (hg : Continuous g) (hp : ∀ u ∈ Icc 0 L, 0 < g u)
    (hc : ConcaveOn ℝ (Icc 0 L) fun u => Real.log (g u)) : Hz L g := by
  intro u v h0 huv hv
  have key : ∀ s ∈ Icc v L, g u * g s ≤ g v * g (s - (v - u)) := by
    intro s hs
    rcases huv.eq_or_lt with rfl | huv'
    · simp
    have hus : 0 < s - u := by linarith [hs.1]
    have mu : u ∈ Icc 0 L := ⟨h0, huv.trans hv⟩
    have ms : s ∈ Icc 0 L := ⟨h0.trans (huv.trans hs.1), hs.2⟩
    have mv : v ∈ Icc 0 L := ⟨h0.trans huv, hv⟩
    have mt : s - (v - u) ∈ Icc 0 L := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have a1 : 0 ≤ (s - v) / (s - u) := div_nonneg (by linarith [hs.1]) hus.le
    have a2 : 0 ≤ (v - u) / (s - u) := div_nonneg (by linarith) hus.le
    have a3 : (s - v) / (s - u) + (v - u) / (s - u) = 1 := by field_simp; ring
    have b1 := hc.2 mu ms a1 a2 a3
    have b2 := hc.2 mu ms a2 a1 (by rw [add_comm]; exact a3)
    simp only [smul_eq_mul] at b1 b2
    rw [show (s - v) / (s - u) * u + (v - u) / (s - u) * s = v by field_simp; ring] at b1
    rw [show (v - u) / (s - u) * u + (s - v) / (s - u) * s = s - (v - u) by field_simp; ring] at b2
    have b3 : Real.log (g u) + Real.log (g s) ≤ Real.log (g v) + Real.log (g (s - (v - u))) := by
      have : Real.log (g u) + Real.log (g s) = ((s - v) / (s - u) + (v - u) / (s - u))
          * (Real.log (g u) + Real.log (g s)) := by rw [a3, one_mul]
      rw [this]; linarith
    rw [← Real.log_mul (hp u mu).ne' (hp s ms).ne', ← Real.log_mul (hp v mv).ne' (hp _ mt).ne']
      at b3
    exact (Real.log_le_log_iff (mul_pos (hp u mu) (hp s ms)) (mul_pos (hp v mv) (hp _ mt))).1 b3
  have h1 : ∫ s in v..L, g u * g s ≤ ∫ s in v..L, g v * g (s - (v - u)) :=
    integral_mono_on hv ((continuous_const.mul hg).intervalIntegrable _ _)
      ((continuous_const.mul (hg.comp (by fun_prop))).intervalIntegrable _ _) key
  rw [integral_const_mul, integral_const_mul, integral_comp_sub_right (fun s => g s),
    sub_sub_cancel] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (hp v ⟨h0.trans huv, hv⟩).le)
  have e1 : T L g u = (∫ s in u..(L - (v - u)), g s) + ∫ s in (L - (v - u))..L, g s :=
    (integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  rw [e1]
  have : 0 ≤ ∫ s in (L - (v - u))..L, g s := integral_nonneg (by linarith) fun t ht =>
    (hp t ⟨by linarith [ht.1], ht.2⟩).le
  linarith

/-- The moments. -/
def mom (L : ℝ) (g : ℝ → ℝ) (j : ℕ) : ℝ := ∫ s in (0 : ℝ)..L, g s * s ^ j

lemma mom_succ (hg : Continuous g) (j : ℕ) : mom L g (j + 1) = (j + 1) * mom L (T L g) j := by
  have hGc := continuous_T (L := L) hg
  have h1 := integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (f := fun s => T L g s * s ^ (j + 1))
    (f' := fun s => -g s * s ^ (j + 1) + T L g s * ((j + 1 : ℕ) * s ^ j))
    (fun s _ => (hasDerivAt_T hg s).mul (hasDerivAt_pow (j + 1) s))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 : T L g L = 0 := by simp [T]
  rw [h2, integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h1
  have e1 : ∫ s in (0 : ℝ)..L, -g s * s ^ (j + 1) = -mom L g (j + 1) := by
    rw [mom, ← integral_neg]; simp
  have e2 : ∫ s in (0 : ℝ)..L, T L g s * ((j + 1 : ℕ) * s ^ j) = (j + 1) * mom L (T L g) j := by
    rw [mom, ← integral_const_mul]; congr 1; ext s; push_cast; ring
  rw [e1, e2] at h1
  simp at h1; linarith

lemma mom_zero : mom L g 0 = T L g 0 := by simp [mom, T]

/-- Positive moments, and `m₀ m₂ ≤ 2 m₁²`, `m₀ m₃ ≤ 3 m₁ m₂`, `m₁ m₄ ≤ 2 m₂ m₃`. -/
lemma mom_ineq (hL : 0 < L) (hg : Continuous g) (hp : ∀ u ∈ Icc 0 L, 0 < g u)
    (hc : ConcaveOn ℝ (Icc 0 L) fun u => Real.log (g u)) :
    0 < mom L g 0 ∧ 0 < mom L g 1 ∧ 0 < mom L g 2 ∧ 0 < mom L g 3 ∧ 0 < mom L g 4 ∧
    mom L g 0 * mom L g 3 ≤ 3 * (mom L g 1 * mom L g 2) ∧
    mom L g 1 * mom L g 4 ≤ 2 * (mom L g 2 * mom L g 3) := by
  have hp' : ∀ u ∈ Ico 0 L, 0 < g u := fun u hu => hp u ⟨hu.1, hu.2.le⟩
  have m0 : (0 : ℝ) ∈ Ico 0 L := ⟨le_rfl, hL⟩
  have k1 := continuous_T (L := L) hg
  have k2 := continuous_T (L := L) k1
  have k3 := continuous_T (L := L) k2
  have k4 := continuous_T (L := L) k3
  have p1 := T_pos hg hp'
  have p2 := T_pos k1 p1
  have p3 := T_pos k2 p2
  have p4 := T_pos k3 p3
  have p5 := T_pos k4 p4
  have z1 := (Hz.of_log hg hp hc).next hg hp'
  have z2 := z1.next k1 p1
  have z3 := z2.next k2 p2
  have q1 := z1.sq k1 le_rfl hL.le
  have q2 := z2.sq k2 le_rfl hL.le
  have q3 := z3.sq k3 le_rfl hL.le
  have e0 : mom L g 0 = T L g 0 := mom_zero
  have e1 : mom L g 1 = T L (T L g) 0 := by rw [mom_succ hg 0, mom_zero]; simp
  have e2 : mom L g 2 = 2 * T L (T L (T L g)) 0 := by
    rw [mom_succ hg 1, mom_succ k1 0, mom_zero]; push_cast; ring
  have e3 : mom L g 3 = 6 * T L (T L (T L (T L g))) 0 := by
    rw [mom_succ hg 2, mom_succ k1 1, mom_succ k2 0, mom_zero]; push_cast; ring
  have e4 : mom L g 4 = 24 * T L (T L (T L (T L (T L g)))) 0 := by
    rw [mom_succ hg 3, mom_succ k1 2, mom_succ k2 1, mom_succ k3 0, mom_zero]; push_cast; ring
  rw [e0, e1, e2, e3, e4]
  have r0 := p1 0 m0
  have r1 := p2 0 m0
  have r2 := p3 0 m0
  have r3 := p4 0 m0
  have r4 := p5 0 m0
  set c0 := T L g 0
  set c1 := T L (T L g) 0
  set c2 := T L (T L (T L g)) 0
  set c3 := T L (T L (T L (T L g))) 0
  set c4 := T L (T L (T L (T L (T L g)))) 0
  have s1 : c0 * c3 ≤ c1 * c2 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos r1 r2)
    nlinarith [mul_le_mul q1 q2 (by positivity) (by positivity)]
  have s2 : c1 * c4 ≤ c2 * c3 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos r2 r3)
    nlinarith [mul_le_mul q2 q3 (by positivity) (by positivity)]
  refine ⟨r0, r1, by positivity, by positivity, by positivity, by linarith, by linarith⟩

end tails

/-! Hurwitz's criterion for nonreal roots, in the degrees 2, 3 and 4. -/

lemma hurwitz2 {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) {y : ℂ} (hi : y.im ≠ 0)
    (h : (A : ℂ) * y ^ 2 + B * y + C = 0) : y.re < 0 := by
  have h2 := congrArg Complex.im h
  simp [pow_two] at h2
  have h3 : 2 * A * y.re + B = 0 := by
    apply mul_right_cancel₀ hi; linear_combination h2
  by_contra! h0
  nlinarith [mul_nonneg hA.le h0]

/-- `y² = 2 p y - m` for `p = Re y` and `m = |y|²`. -/
lemma quad (y : ℂ) : y ^ 2 = 2 * (y.re : ℂ) * y - ((y.re ^ 2 + y.im ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [pow_two] <;> ring

lemma lin_zero {y : ℂ} (hi : y.im ≠ 0) {u v : ℝ} (h : (u : ℂ) * y + v = 0) : u = 0 ∧ v = 0 := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp [hi] at h1
  subst h1
  simpa using h2

lemma hurwitz3 {A B C : ℝ} (hA : 0 < A) (hC : C < A * B) {y : ℂ} (hi : y.im ≠ 0)
    (h : y ^ 3 + (A : ℂ) * y ^ 2 + B * y + C = 0) : y.re < 0 := by
  by_contra! h0
  set p := y.re
  set m := y.re ^ 2 + y.im ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hq := quad y
  rw [← hm] at hq
  obtain ⟨h1, h2⟩ := lin_zero (u := B - m + 2 * p * (A + 2 * p)) (v := C - m * (A + 2 * p)) hi (by
    push_cast
    linear_combination h - (y + A + 2 * (p : ℂ)) * hq)
  have : A * B - C = -(2 * p * ((A + 2 * p) * A + m)) := by
    linear_combination A * h1 - h2
  have : 0 ≤ 2 * p * ((A + 2 * p) * A + m) := by positivity
  linarith

lemma hurwitz4 {A B C E : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hH : C ^ 2 + A ^ 2 * E < A * B * C) {y : ℂ} (hi : y.im ≠ 0)
    (h : y ^ 4 + (A : ℂ) * y ^ 3 + B * y ^ 2 + C * y + E = 0) : y.re < 0 := by
  by_contra! h0
  set p := y.re
  set m := y.re ^ 2 + y.im ^ 2 with hm
  have hq := quad y
  rw [← hm] at hq
  set s := A + 2 * p with hs
  set t := B - m + 2 * p * s with ht
  obtain ⟨h1, h2⟩ := lin_zero (u := C - m * s + 2 * p * t) (v := E - m * t) hi (by
    rw [ht, hs]
    push_cast
    linear_combination h - (y ^ 2 + (A + 2 * (p : ℂ)) * y + (B - m + 2 * p * (A + 2 * p))) * hq)
  have key : A * B * C - C ^ 2 - A ^ 2 * E = -(2 * p * s * ((m - t) ^ 2 + A * C)) := by
    have e1 : A = s - 2 * p := by rw [hs]; ring
    have e2 : B = t + m - 2 * p * s := by rw [ht]; ring
    have e3 : C = m * s - 2 * p * t := by linarith
    have e4 : E = m * t := by linarith
    rw [e4, e3, e2, e1]; ring
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have : 0 ≤ 2 * p * s * ((m - t) ^ 2 + A * C) := by positivity
  linarith

/-- The core: nonreal roots of `∫_0^L g(s) (y+s)^r ds` have negative real part. -/
lemma re_neg {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 L))
    (hp : ∀ u ∈ Icc 0 L, 0 < g u) (hc : ConcaveOn ℝ (Icc 0 L) fun u => Real.log (g u))
    {r : ℕ} (hr : 2 ≤ r) (hr4 : r ≤ 4) {q : ℝ[X]}
    (hq : ∀ y : ℝ, q.eval y = ∫ s in (0 : ℝ)..L, g s * (y + s) ^ r)
    {y : ℂ} (hy : aeval y q = 0) (hi : y.im ≠ 0) : y.re < 0 := by
  set G := IccExtend hL.le ((Icc 0 L).domRestrict g) with hG
  have hGc : Continuous G := (continuousOn_iff_continuous_domRestrict.1 hg).Icc_extend'
  have hGg : ∀ u ∈ Icc 0 L, G u = g u := fun u hu => by rw [hG, IccExtend_of_mem _ _ hu]; rfl
  obtain ⟨m0, m1, m2, m3, m4, i1, i2⟩ := mom_ineq hL hGc (fun u hu => by rw [hGg u hu]; exact hp u hu)
    (hc.congr fun u hu => by simp only [hGg u hu])
  have hsum : q = ∑ k ∈ range (r + 1), C (r.choose k * mom L G k) * X ^ (r - k) := by
    apply Polynomial.funext
    intro x
    rw [hq, eval_finsetSum]
    have e1 : ∫ s in (0 : ℝ)..L, g s * (x + s) ^ r
        = ∫ s in (0 : ℝ)..L, ∑ k ∈ range (r + 1), r.choose k * x ^ (r - k) * (G s * s ^ k) := by
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le hL.le] at hs
      rw [hGg s hs, add_comm x s, add_pow, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e1, integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    simp [mom]; ring
  rw [hsum, map_sum] at hy
  simp only [map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at hy
  set M0 := mom L G 0
  set M1 := mom L G 1
  set M2 := mom L G 2
  set M3 := mom L G 3
  set M4 := mom L G 4
  have m0' : (M0 : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  interval_cases r
  · refine hurwitz2 (A := M0) (B := 2 * M1) (C := M2) m0 (by positivity) hi ?_
    simp [sum_range_succ, Nat.choose] at hy
    push_cast; linear_combination hy
  · refine hurwitz3 (A := 3 * M1 / M0) (B := 3 * M2 / M0) (C := M3 / M0) (by positivity) ?_ hi ?_
    · rw [div_mul_div_comm, div_lt_div_iff₀ m0 (by positivity)]
      nlinarith [mul_pos m0 (mul_pos m1 m2), mul_le_mul_of_nonneg_left i1 m0.le]
    · simp [sum_range_succ, Nat.choose] at hy
      push_cast; field_simp; linear_combination hy
  · refine hurwitz4 (A := 4 * M1 / M0) (B := 6 * M2 / M0) (C := 4 * M3 / M0) (E := M4 / M0)
      (by positivity) (by positivity) ?_ hi ?_
    · have e : 4 * M1 / M0 * (6 * M2 / M0) * (4 * M3 / M0)
          - ((4 * M3 / M0) ^ 2 + (4 * M1 / M0) ^ 2 * (M4 / M0))
          = 16 * (6 * (M1 * M2 * M3) - M0 * M3 ^ 2 - M1 ^ 2 * M4) / M0 ^ 3 := by
        field_simp; ring
      rw [← sub_pos, e]
      have : 0 < 6 * (M1 * M2 * M3) - M0 * M3 ^ 2 - M1 ^ 2 * M4 := by
        nlinarith [mul_le_mul_of_nonneg_right i1 m3.le, mul_le_mul_of_nonneg_left i2 m1.le,
          mul_pos (mul_pos m1 m2) m3]
      positivity
    · simp [sum_range_succ, Nat.choose] at hy
      push_cast; field_simp; linear_combination hy

/-- **All pairs for `r = 2, 3, 4`.** If `f^(r+1)` has no zero on `[a, b]` and `log |f^(r+1)|` is
concave there, then every nonreal root of `P_b - P_a` has real part strictly between `a` and `b`. -/
theorem log_concave_case (hr : 2 ≤ r) (hr4 : r ≤ 4) (ha : 0 < a) (hab : a < b)
    (hf : ContDiffOn ℝ (r + 1) f (Ioi 0)) (h0 : ∀ t ∈ Icc a b, iteratedDeriv (r + 1) f t ≠ 0)
    (hc : ConcaveOn ℝ (Icc a b) fun t => Real.log |iteratedDeriv (r + 1) f t|)
    {z : ℂ} (hz : aeval z (D f r a b) = 0) (hi : z.im ≠ 0) : a < z.re ∧ z.re < b := by
  have hI : Icc a b ⊆ Ioi 0 := fun t ht => ha.trans_le ht.1
  have hcont := (continuousOn_iter isOpen_Ioi hf).mono hI
  set F := iteratedDeriv (r + 1) f with hF
  have hrf : (0 : ℝ) < r ! := by positivity
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t ∈ Icc a b, |F t| = σ * F t := by
    rcases sign_const hcont h0 with h | h
    · exact ⟨1, one_ne_zero, fun t ht => by rw [abs_of_pos (h t ht), one_mul]⟩
    · exact ⟨-1, by norm_num, fun t ht => by rw [abs_of_neg (h t ht), neg_one_mul]⟩
  have hint : ∀ x, (D f r a b).eval x * (σ * r !) = ∫ t in a..b, |F t| * (x - t) ^ r := fun x => by
    rw [eval_D isOpen_Ioi hf hab.le hI, ← integral_mul_const]
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hab.le] at ht
    rw [hs t ht, ← hF]; field_simp
  have hL : 0 < b - a := sub_pos.2 hab
  constructor
  · -- the end `a`: `s = t - a`, `y = a - z`
    have hm : MapsTo (fun s : ℝ => s + a) (Icc 0 (b - a)) (Icc a b) := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := re_neg hL (g := fun s => |F (s + a)|) (r := r)
      ((hcont.comp (by fun_prop) hm).abs) (fun u hu => abs_pos.2 (h0 _ (hm hu)))
      (by
        refine ⟨convex_Icc _ _, fun x hx y hy s t h1 h2 h3 => ?_⟩
        have := hc.2 (hm hx) (hm hy) h1 h2 h3
        simp only [smul_eq_mul] at this ⊢
        rwa [show s * (x + a) + t * (y + a) = s * x + t * y + a by
          linear_combination a * h3] at this)
      hr hr4 (q := C ((-1) ^ r * (σ * r !)) * (D f r a b).comp (C a - X))
      (fun y => by
        rw [eval_mul, eval_C, eval_comp, mul_comm, mul_left_comm, mul_comm (eval _ _)]
        simp only [eval_sub, eval_C, eval_X]
        have h2 := hint (a - y)
        have h3 := integral_comp_add_right (a := 0) (b := b - a)
          (fun t => |F t| * (a - y - t) ^ r) a
        rw [zero_add, sub_add_cancel] at h3
        rw [mul_comm (σ * (r ! : ℝ)), h2, ← h3, ← integral_const_mul]
        congr 1; ext s
        rw [show a - y - (s + a) = -1 * (y + s) by ring, mul_pow, mul_left_comm, ← mul_assoc _ _ ((y + s) ^ r),
          ← mul_pow]
        simp)
      (y := a - z) (by simp [aeval_comp, hz]) (by simpa using hi)
    simp at h1; linarith
  · -- the end `b`: `s = b - t`, `y = z - b`
    have hm : MapsTo (fun s : ℝ => b - s) (Icc 0 (b - a)) (Icc a b) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 := re_neg hL (g := fun s => |F (b - s)|) (r := r)
      ((hcont.comp (by fun_prop) hm).abs) (fun u hu => abs_pos.2 (h0 _ (hm hu)))
      (by
        refine ⟨convex_Icc _ _, fun x hx y hy s t h1 h2 h3 => ?_⟩
        have := hc.2 (hm hx) (hm hy) h1 h2 h3
        simp only [smul_eq_mul] at this ⊢
        rwa [show s * (b - x) + t * (b - y) = b - (s * x + t * y) by
          linear_combination b * h3] at this)
      hr hr4 (q := C (σ * r !) * (D f r a b).comp (X + C b))
      (fun y => by
        rw [eval_mul, eval_C, eval_comp, mul_comm]
        simp only [eval_add, eval_C, eval_X]
        have h3 := integral_comp_sub_left (a := 0) (b := b - a)
          (fun t => |F t| * (y + b - t) ^ r) b
        rw [sub_sub_cancel, sub_zero] at h3
        rw [hint, ← h3]
        congr 1; ext s
        rw [show y + b - (b - s) = y + s by ring])
      (y := z - b) (by simp [aeval_comp, hz]) (by simpa using hi)
    simpa using h1

/-- **Conjecture 2 holds for `r ≤ 4`** (there is no nonreal root for `r ≤ 1`). -/
theorem conjecture2_le_four {n : ℕ} (hr : 2 ≤ r) (hr4 : r ≤ 4) (hn : r + 1 ≤ n) (ha : 0 < a)
    (hab : a < b) {z : ℂ} (hz : aeval z (D (fun x => x ^ n) r a b) = 0) (hi : z.im ≠ 0) :
    a < z.re ∧ z.re < b := by
  have hK : (0 : ℝ) < n.descFactorial (r + 1) := by exact_mod_cast Nat.descFactorial_pos.2 hn
  have hF : ∀ t : ℝ, iteratedDeriv (r + 1) (fun x : ℝ => x ^ n) t
      = n.descFactorial (r + 1) * t ^ (n - (r + 1)) := fun t => by rw [iteratedDeriv_pow]
  have hpos : ∀ t ∈ Icc a b, 0 < iteratedDeriv (r + 1) (fun x : ℝ => x ^ n) t := fun t ht => by
    have : 0 < t := ha.trans_le ht.1
    rw [hF]; positivity
  refine log_concave_case hr hr4 ha hab (f := fun x : ℝ => x ^ n)
    (contDiff_id.pow n).contDiffOn (fun t ht => (hpos t ht).ne') ?_ hz hi
  have h1 : ConcaveOn ℝ (Icc a b) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset (fun t ht => ha.trans_le ht.1) (convex_Icc _ _)
  refine ((h1.smul (Nat.cast_nonneg (α := ℝ) (n - (r + 1)))).add
    (concaveOn_const (Real.log (n.descFactorial (r + 1))) (convex_Icc a b))).congr fun t ht => ?_
  have : 0 < t := ha.trans_le ht.1
  simp only [Pi.add_apply, smul_eq_mul]
  rw [abs_of_pos (hpos t ht), hF, Real.log_mul hK.ne' (by positivity), Real.log_pow]
  ring

/-! ## Conjecture 2: a root to the right of `b` for every `r ≥ 5` -/

/-- If no root of the real polynomial `p` has positive real part, and not all roots are purely
imaginary, then `p (-w) ≠ p w` for every `w` that is not purely imaginary. -/
lemma eval_neg_ne {p : ℝ[X]} (hz : ∀ z : ℂ, aeval z p = 0 → z.re ≤ 0)
    (hn : p.nextCoeff ≠ 0) {w : ℂ} (hw : 0 < w.re) : aeval (-w) p ≠ aeval w p := by
  set q := p.map (algebraMap ℝ ℂ) with hq
  have e : ∀ w : ℂ, aeval w p = q.eval w := fun w => by simp [hq, aeval_def, eval_map]
  have hp0 : p ≠ 0 := fun h => hn (by simp [h, nextCoeff])
  have hq0 : q ≠ 0 := by rwa [hq, Ne, Polynomial.map_eq_zero]
  have hzq : ∀ z ∈ q.roots, z.re ≤ 0 := fun z h => hz z (by rw [e]; exact (mem_roots'.1 h).2)
  have hstrict : ∃ z ∈ q.roots, z.re < 0 := by
    by_contra! hcon
    have h1 := (splits_map p).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    have h2 : (q.roots.sum).re = 0 := by
      have : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re = 0) → s.sum.re = 0 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons z s ih =>
          intro hs
          rw [Multiset.sum_cons, Complex.add_re, hs z (by simp), ih fun y hy => hs y (by simp [hy]),
            add_zero]
      exact this _ fun z h => le_antisymm (hzq z h) (hcon z h)
    apply hn
    have h3 : (q.nextCoeff).re = 0 := by
      rw [hq, h1, ← hq, hq, leadingCoeff_map, ← hq]
      simp [h2]
    rw [hq, nextCoeff_map (algebraMap ℝ ℂ).injective] at h3
    simpa using h3
  have key : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re ≤ 0) →
      ‖(s.map fun z => -(starRingEnd ℂ w) - z).prod‖ ≤ ‖(s.map fun z => w - z).prod‖ ∧
      0 < ‖(s.map fun z => w - z).prod‖ ∧
      ((∃ z ∈ s, z.re < 0) →
      ‖(s.map fun z => -(starRingEnd ℂ w) - z).prod‖ < ‖(s.map fun z => w - z).prod‖) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      intro hs
      obtain ⟨i1, i2, i3⟩ := ih fun y hy => hs y (by simp [hy])
      have hz0 := hs z (by simp)
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      have hsq : ‖w - z‖ ^ 2 - ‖-(starRingEnd ℂ w) - z‖ ^ 2 = -4 * w.re * z.re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp; ring
      have hle : ‖-(starRingEnd ℂ w) - z‖ ≤ ‖w - z‖ :=
        le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
      have hpos : 0 < ‖w - z‖ := norm_pos_iff.2 fun h => by
        have := congrArg Complex.re h
        simp at this; linarith
      refine ⟨mul_le_mul hle i1 (norm_nonneg _) (norm_nonneg _), mul_pos hpos i2, ?_⟩
      rintro ⟨y, hy, hy0⟩
      rcases Multiset.mem_cons.1 hy with rfl | hy
      · have hlt : ‖-(starRingEnd ℂ w) - y‖ < ‖w - y‖ :=
          (abs_lt_of_sq_lt_sq' (by nlinarith) (norm_nonneg _)).2
        exact (mul_le_mul_of_nonneg_left i1 (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hlt i2)
      · exact mul_lt_mul' hle (i3 ⟨y, hy, hy0⟩) (norm_nonneg _) hpos
  have h1 := (key _ hzq).2.2 hstrict
  have hl : 0 < ‖q.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hq0)
  have h2 : ‖q.eval (-(starRingEnd ℂ w))‖ < ‖q.eval w‖ := by
    rw [(splits_map p).eval_eq_prod_roots, (splits_map p).eval_eq_prod_roots, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left h1 hl
  intro h
  rw [← e, ← e, ← map_neg, aeval_conj, RCLike.norm_conj, h] at h2
  exact lt_irrefl _ h2

/-- All complex roots are real. -/
def RealRooted (Q : ℂ[X]) : Prop := ∀ z, Q.eval z = 0 → z.im = 0

lemma RealRooted.derivative {Q : ℂ[X]} (h : RealRooted Q) (hd : 0 < Q.natDegree) :
    RealRooted (Polynomial.derivative Q) := by
  intro z hz
  have hd' : 0 < Q.degree := natDegree_pos_iff_degree_pos.1 hd
  have h0 : Polynomial.derivative Q ≠ 0 := fun h0 => by
    have := derivative_eq_zero.1 h0
    omega
  have h1 := rootSet_derivative_subset_convexHull_rootSet hd'
    ((mem_rootSet_of_ne h0).2 (by simpa using hz))
  have h2 : convexHull ℝ (Q.rootSet ℂ) ⊆ {z : ℂ | z.im = 0} := by
    refine convexHull_min (fun y hy => h y (by simpa using (mem_rootSet.1 hy).2)) ?_
    intro x hx y hy s t _ _ _
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  exact h2 h1

lemma RealRooted.iterate {Q : ℂ[X]} (h : RealRooted Q) (j : ℕ) (hd : j < Q.natDegree) :
    RealRooted (Polynomial.derivative^[j] Q) ∧
      (Polynomial.derivative^[j] Q).natDegree = Q.natDegree - j := by
  induction j with
  | zero => exact ⟨h, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨h1.derivative (by omega), ?_⟩
    rw [natDegree_derivative, h2]
    omega

/-- Newton's inequality for the last three coefficients of a real-rooted polynomial. -/
lemma newton {Q : ℂ[X]} (h : RealRooted Q) {M : ℕ} (hd : Q.natDegree = M + 2) {x y z : ℝ}
    (hx : Q.coeff M = x) (hy : Q.coeff (M + 1) = y) (hz : Q.coeff (M + 2) = z) (hz0 : z ≠ 0) :
    2 * (M + 2) * (x * z) ≤ (M + 1) * y ^ 2 := by
  by_contra! hcon
  set R := Polynomial.derivative^[M] Q with hR
  have hRr : RealRooted R := (h.iterate M (by omega)).1
  have hRd : R.natDegree < 3 := by rw [hR, (h.iterate M (by omega)).2]; omega
  have hf : (0 : ℝ) < M ! := by positivity
  have c0 : R.coeff 0 = ((M ! * x : ℝ) : ℂ) := by
    rw [hR, coeff_iterate_derivative, zero_add, hx, Nat.descFactorial_self]; simp
  have c1 : R.coeff 1 = (((M + 1) * M ! * y : ℝ) : ℂ) := by
    have h1 := Nat.factorial_mul_descFactorial (show M ≤ 1 + M by omega)
    rw [show 1 + M - M = 1 by omega, Nat.factorial_one, one_mul, add_comm 1 M,
      Nat.factorial_succ] at h1
    rw [hR, coeff_iterate_derivative, add_comm 1 M, hy, h1]; simp
  have c2 : R.coeff 2 = (((M + 2) * (M + 1) * M ! / 2 * z : ℝ) : ℂ) := by
    have h1 := Nat.factorial_mul_descFactorial (show M ≤ 2 + M by omega)
    rw [show 2 + M - M = 2 by omega, Nat.factorial_two, add_comm 2 M,
      Nat.factorial_succ, Nat.factorial_succ] at h1
    have h2 : (((M + 2).descFactorial M : ℕ) : ℂ) = (M + 2) * (M + 1) * M ! / 2 := by
      have := congrArg (Nat.cast (R := ℂ)) h1
      push_cast at this
      linear_combination this / 2
    rw [hR, coeff_iterate_derivative, add_comm 2 M, hz, nsmul_eq_mul, h2]; push_cast; ring
  set A : ℝ := (M + 2) * (M + 1) * M ! / 2 * z with hA
  set B : ℝ := (M + 1) * M ! * y with hB
  set E : ℝ := M ! * x with hE
  have hA0 : A ≠ 0 := by rw [hA]; positivity
  have hdisc : 0 < 4 * A * E - B ^ 2 := by
    have : 4 * A * E - B ^ 2
        = (M + 1) * (M ! : ℝ) ^ 2 * (2 * (M + 2) * (x * z) - (M + 1) * y ^ 2) := by
      rw [hA, hB, hE]; ring
    rw [this]
    exact mul_pos (by positivity) (by linarith)
  set s := Real.sqrt (4 * A * E - B ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hdisc
  have hs2 : (s : ℂ) ^ 2 = 4 * A * E - B ^ 2 := by
    rw [← Complex.ofReal_pow, hs, Real.sq_sqrt hdisc.le]; push_cast; ring
  have hroot := hRr (((-B / (2 * A) : ℝ) : ℂ) + ((s / (2 * A) : ℝ) : ℂ) * Complex.I) (by
    rw [eval_eq_sum_range' hRd]
    simp only [sum_range_succ, Finset.range_zero, sum_empty, c0, c1, c2]
    have hA1 : (A : ℂ) ≠ 0 := by exact_mod_cast hA0
    push_cast
    field_simp
    linear_combination (s : ℂ) ^ 2 * Complex.I_sq - hs2)
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one] at hroot
  exact (div_ne_zero hs0.ne' (mul_ne_zero two_ne_zero hA0)) (by simpa using hroot)

lemma odd_part (c : ℕ → ℂ) (w : ℂ) (M : ℕ) :
    ∑ j ∈ range (2 * M), c j * w ^ j - ∑ j ∈ range (2 * M), c j * (-w) ^ j
      = 2 * w * ∑ k ∈ range M, c (2 * k + 1) * (w ^ 2) ^ k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ _ (2 * M + 1), sum_range_succ _ (2 * M), sum_range_succ _ M, mul_add, ← ih,
      Even.neg_pow (even_two_mul M), Odd.neg_pow (odd_two_mul_add_one M)]
    ring

/-- A test for a root with positive real part. Let `p` have degree `2M+5` or `2M+6`. If all roots
had real part at most 0, the odd part of `p` would be real-rooted and Newton's inequality would
hold for its last three coefficients. -/
lemma root_right {p : ℝ[X]} {M : ℕ} (hd : p.natDegree = 2 * M + 5 ∨ p.natDegree = 2 * M + 6)
    (h5 : p.coeff (2 * M + 5) ≠ 0) (hn : p.nextCoeff ≠ 0)
    (h : (M + 1) * p.coeff (2 * M + 3) ^ 2
      < 2 * (M + 2) * (p.coeff (2 * M + 1) * p.coeff (2 * M + 5))) :
    ∃ z : ℂ, aeval z p = 0 ∧ 0 < z.re := by
  by_contra! hcon
  set Q : ℂ[X] := ∑ k ∈ range (M + 3), C ((p.coeff (2 * k + 1) : ℝ) : ℂ) * X ^ k with hQ
  have hc : ∀ k < M + 3, Q.coeff k = (p.coeff (2 * k + 1) : ℝ) := fun k hk => by
    simp [hQ, finsetSum_coeff, coeff_X_pow, hk]
  have hQd : Q.natDegree = M + 2 := by
    refine le_antisymm (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
      (le_natDegree_of_ne_zero ?_)
    · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      simp at hk; omega
    · rw [hc _ (by omega)]
      exact_mod_cast h5
  have hev : ∀ w : ℂ, aeval w p - aeval (-w) p = 2 * w * Q.eval (w ^ 2) := by
    intro w
    have h1 : p.natDegree < 2 * (M + 4) := by omega
    have h2 : p.coeff (2 * (M + 3) + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [aeval_eq_sum_range' h1, aeval_eq_sum_range' h1]
    simp only [Algebra.smul_def, Complex.coe_algebraMap]
    rw [odd_part (fun j => ((p.coeff j : ℝ) : ℂ)), sum_range_succ, h2, hQ, eval_finsetSum]
    simp
  have hrr : RealRooted Q := by
    intro u hu
    by_contra him
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by norm_num)
    have hre : w.re ≠ 0 := fun h0 => him (by rw [← hw, pow_two, Complex.mul_im, h0]; ring)
    have h1 := hev w
    rw [hw, hu, mul_zero, sub_eq_zero] at h1
    rcases lt_or_gt_of_ne hre with h2 | h2
    · refine eval_neg_ne hcon hn (w := -w) (by simpa using h2) ?_
      rw [neg_neg]; exact h1
    · exact eval_neg_ne hcon hn h2 h1.symm
  have h1 := newton hrr hQd (hc M (by omega)) (hc (M + 1) (by omega)) (hc (M + 2) (by omega)) h5
  rw [show 2 * (M + 1) + 1 = 2 * M + 3 by ring, show 2 * (M + 2) + 1 = 2 * M + 5 by ring] at h1
  linarith

/-! ### The powers `x^n` -/

/-- Coefficient `j` of the Taylor polynomial of `x^n` at `c`, written in powers of `x - 1`. -/
def g (n r j : ℕ) (c : ℝ) : ℝ :=
  ∑ k ∈ range (r + 1), (n.choose k * c ^ (n - k)) * ((1 - c) ^ (k - j) * k.choose j)

lemma iter_pow (n k : ℕ) (c : ℝ) :
    iteratedDeriv k (fun x : ℝ => x ^ n) c / k ! = n.choose k * c ^ (n - k) := by
  rw [iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose]
  have : (k ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma coeff_shift (n r j : ℕ) (c : ℝ) :
    ((P (fun x => x ^ n) r c).comp (X + C 1)).coeff j = g n r j c := by
  simp only [P, iter_pow, Polynomial.sum_comp, finsetSum_coeff, g]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_assoc, ← C_sub, coeff_C_mul,
    coeff_X_add_C_pow]

lemma g_one {n r j : ℕ} (hj : j ≤ r) : g n r j 1 = n.choose j := by
  rw [g, sum_eq_single j]
  · simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · have : k - j ≠ 0 := by omega
      simp [this]
  · intro h; simp at h; omega

lemma g_zero {n r j : ℕ} (hn : r < n) : g n r j 0 = 0 := by
  refine sum_eq_zero fun k hk => ?_
  simp at hk
  have : n - k ≠ 0 := by omega
  simp [this]

lemma g_tendsto {n r j : ℕ} (hn : r < n) (hj : j ≤ r) :
    Filter.Tendsto (fun a => g n r j 1 - g n r j a) (𝓝[>] 0) (𝓝 (n.choose j)) := by
  have h : Continuous (g n r j) := by unfold g; fun_prop
  have h1 : Filter.Tendsto (fun a => g n r j 1 - g n r j a) (𝓝 0) (𝓝 (g n r j 1 - g n r j 0)) :=
    ((continuous_const.sub h : Continuous fun a => g n r j 1 - g n r j a)).tendsto 0
  rw [g_zero hn, sub_zero] at h1
  nth_rw 2 [g_one hj] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- For powers, `P_b - P_a` has no real root in `[b, ∞)`. -/
lemma pow_no_real {n r : ℕ} (hn : r < n) {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : b ≤ x) :
    0 < (D (fun x => x ^ n) r a b).eval x := by
  have hs : ContDiffOn ℝ (r + 1) (fun x : ℝ => x ^ n) univ := (contDiff_id.pow n).contDiffOn
  rw [eval_D isOpen_univ hs hab.le (Set.subset_univ _)]
  have hp : ∀ t : ℝ, 0 < t → 0 < iteratedDeriv (r + 1) (fun x : ℝ => x ^ n) t / r ! := by
    intro t ht
    have h1 := iter_pow n (r + 1) t
    have h2 : 0 < (n.choose (r + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have h3 : 0 < iteratedDeriv (r + 1) (fun x : ℝ => x ^ n) t / (r + 1)! := by
      rw [h1]; positivity
    exact div_pos (by simpa [div_pos_iff_of_pos_right, Nat.factorial_pos] using h3) (by positivity)
  refine integral_pos hab ?_ (fun t ht => ?_) ⟨a, by simp [hab.le], ?_⟩
  · refine (((continuousOn_iter (r := r) isOpen_univ hs).mono
      (Set.subset_univ _)).div_const _).mul (by fun_prop)
  · exact mul_nonneg (hp t (ha.trans ht.1)).le (pow_nonneg (by linarith [ht.2]) _)
  · exact mul_pos (hp a ha) (pow_pos (by linarith) _)

/-- The binomial coefficients violate Newton's inequality. -/
lemma choose_ineq {n M : ℕ} (hn : 2 * M + 5 < n)
    (h : (2 * M + 5) * (n - (2 * M + 1)) * (n - (2 * M + 2) : ℝ)
      < 2 * (2 * M + 3) * (n - (2 * M + 3)) * (n - (2 * M + 4))) :
    ((M : ℝ) + 1) * (n.choose (2 * M + 3) : ℝ) ^ 2
      < 2 * (M + 2) * (n.choose (2 * M + 1) * n.choose (2 * M + 5)) := by
  have step : ∀ j < n, (n.choose (j + 1) : ℝ) = n.choose j * (n - j) / (j + 1) := fun j hj => by
    have := Nat.choose_succ_right_eq n j
    rw [eq_div_iff (by positivity), ← Nat.cast_sub hj.le]
    exact_mod_cast this
  have hx : (0 : ℝ) < n.choose (2 * M + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [step (2 * M + 4) (by omega), step (2 * M + 3) (by omega), step (2 * M + 2) (by omega),
    step (2 * M + 1) (by omega)]
  set x : ℝ := (n.choose (2 * M + 1) : ℝ)
  have hn' : (2 * M + 5 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rw [← sub_pos] at h ⊢
  have e : 2 * ((M : ℝ) + 2) * (x * (x * (n - (2 * M + 1)) / (2 * M + 1 + 1)
        * (n - (2 * M + 2)) / (2 * M + 2 + 1) * (n - (2 * M + 3)) / (2 * M + 3 + 1)
        * (n - (2 * M + 4)) / (2 * M + 4 + 1)))
      - (M + 1) * (x * (n - (2 * M + 1)) / (2 * M + 1 + 1) * (n - (2 * M + 2)) / (2 * M + 2 + 1)) ^ 2
      = x ^ 2 * (n - (2 * M + 1)) * (n - (2 * M + 2)) / (4 * (M + 1) * (2 * M + 3) ^ 2 * (2 * M + 5))
        * (2 * (2 * M + 3) * (n - (2 * M + 3)) * (n - (2 * M + 4))
          - (2 * M + 5) * (n - (2 * M + 1)) * (n - (2 * M + 2))) := by
    field_simp
    ring
  rw [e]
  have h1 : (0 : ℝ) < n - (2 * M + 1) := by linarith
  have h2 : (0 : ℝ) < n - (2 * M + 2) := by linarith
  positivity

/-- **Conjecture 2 fails for every `r ≥ 5`.** Let `r ≥ 7` and `n ≥ r + 9`, or `r ∈ {5, 6}` and
`n ≥ 25`. For `f(x) = x^n`, `b = 1` and every small enough `a > 0`, the polynomial `P_b - P_a` has
a pair of conjugate nonreal roots with real part larger than `b`. -/
theorem root_beyond {n r : ℕ} (h : 7 ≤ r ∧ r + 9 ≤ n ∨ 5 ≤ r ∧ 25 ≤ n ∧ r ≤ 6) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ z : ℂ, aeval z (D (fun x => x ^ n) r a 1) = 0 ∧
      aeval (starRingEnd ℂ z) (D (fun x => x ^ n) r a 1) = 0 ∧ z.im ≠ 0 ∧ 1 < z.re := by
  obtain ⟨M, hM⟩ : ∃ M, r = 2 * M + 5 ∨ r = 2 * M + 6 := ⟨(r - 5) / 2, by omega⟩
  have hrn : r < n := by omega
  have t := fun j hj => g_tendsto (j := j) hrn hj
  have hpos : ∀ j ≤ r, (0 : ℝ) < n.choose j := fun j hj => by
    exact_mod_cast Nat.choose_pos (by omega)
  have hineq := choose_ineq (n := n) (M := M) (by omega) (by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      obtain ⟨N, rfl⟩ : ∃ N, n = 2 * M + 14 + N := ⟨n - (2 * M + 14), by omega⟩
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hM1) hN, mul_nonneg (sub_nonneg.2 hM1) (mul_nonneg hN hN),
        mul_nonneg hN hN]
    · obtain rfl : M = 0 := by omega
      obtain ⟨N, rfl⟩ : ∃ N, n = 25 + N := ⟨n - 25, by omega⟩
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      push_cast
      nlinarith [mul_nonneg hN hN])
  have e1 := (((t (2 * M + 3) (by omega)).pow 2).const_mul ((M : ℝ) + 1)).eventually_lt
    (((t (2 * M + 1) (by omega)).mul (t (2 * M + 5) (by omega))).const_mul (2 * ((M : ℝ) + 2)))
    hineq
  have e2 := (t (2 * M + 5) (by omega)).eventually_const_lt (hpos _ (by omega))
  have e3 := (t r le_rfl).eventually_const_lt (hpos _ le_rfl)
  have e4 := (t (r - 1) (by omega)).eventually_const_lt (hpos _ (by omega))
  have e5 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).eventually_lt_const one_pos
  filter_upwards [e1, e2, e3, e4, e5, self_mem_nhdsWithin] with a h1 h2 h3 h4 h5 h6
  set p := (D (fun x => x ^ n) r a 1).comp (X + C 1) with hp
  have hc : ∀ j, p.coeff j = g n r j 1 - g n r j a := fun j => by
    rw [hp, D, sub_comp, coeff_sub, coeff_shift, coeff_shift]
  have hd : p.natDegree = r := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hc]; exact h3.ne'))
    rw [hp, natDegree_comp, natDegree_X_add_C, mul_one]
    exact natDegree_D_le
  obtain ⟨z, hz, hz0⟩ := root_right (p := p) (M := M) (by omega) (by rw [hc]; exact h2.ne')
    (by rw [nextCoeff_of_natDegree_pos (by omega), hd, hc]; exact h4.ne')
    (by rw [hc, hc, hc]; exact h1)
  have hz1 : aeval (z + 1) (D (fun x => x ^ n) r a 1) = 0 := by
    rw [hp, aeval_comp] at hz
    simpa using hz
  refine ⟨z + 1, hz1, by rw [aeval_conj, hz1, map_zero], fun him => ?_, by simpa using hz0⟩
  have hzr : z + 1 = (((z + 1).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · rw [him, Complex.ofReal_im]
  have h7 := pow_no_real hrn h6 h5 (x := (z + 1).re) (by simpa using hz0.le)
  rw [hzr, ← Complex.coe_algebraMap, aeval_algebraMap_apply, Complex.coe_algebraMap,
    Complex.ofReal_eq_zero, coe_aeval_eq_eval] at hz1
  exact h7.ne' hz1

/-- Conjecture 2 is false for every `r ≥ 5`. -/
theorem conjecture2_false {r : ℕ} (hr : 5 ≤ r) : ∃ n ≥ r + 1, ∃ a b : ℝ, 0 < a ∧ a < b ∧
    ∃ z : ℂ, aeval z (D (fun x => x ^ n) r a b) = 0 ∧
      aeval (starRingEnd ℂ z) (D (fun x => x ^ n) r a b) = 0 ∧ z.im ≠ 0 ∧ b < z.re := by
  have h := root_beyond (n := r + 20) (r := r) (by omega)
  have e5 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).eventually_lt_const one_pos
  obtain ⟨a, h1, h2, h3⟩ := (h.and (e5.and self_mem_nhdsWithin)).exists
  exact ⟨r + 20, by omega, a, 1, h3, h2, h1⟩

/-! ### One explicit example -/

lemma aeval_P_pow (n r : ℕ) (c : ℝ) (z : ℂ) : aeval z (P (fun x => x ^ n) r c)
    = ∑ k ∈ range (r + 1), (n.choose k * c ^ (n - k) : ℂ) * (z - c) ^ k := by
  simp only [P, iter_pow, map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C,
    Complex.coe_algebraMap]
  push_cast
  rfl

/-- `f(x) = x^12`, `r = 7`, `a = 1`, `b = 10`: a pair of conjugate roots of `P_b - P_a` has real part
larger than 10. The proof looks at one point `z₀` near the root: if every root had real part at most
10, then `|P_b - P_a|` at `z₀` would be larger than it is. -/
theorem example_12 : ∃ z : ℂ, aeval z (D (fun x => x ^ 12) 7 1 10) = 0 ∧
    aeval (starRingEnd ℂ z) (D (fun x => x ^ 12) 7 1 10) = 0 ∧ z.im ≠ 0 ∧ 10 < z.re := by
  by_contra! hcon
  have hz : ∀ z : ℂ, aeval z (D (fun x => x ^ 12) 7 1 10) = 0 → z.re ≤ 10 := by
    intro z hz
    by_cases him : z.im = 0
    · by_contra! hlt
      have hzr : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
      have h7 := pow_no_real (n := 12) (r := 7) (by norm_num) one_pos
        (by norm_num : (1 : ℝ) < 10) hlt.le
      rw [hzr, ← Complex.coe_algebraMap, aeval_algebraMap_apply, Complex.coe_algebraMap,
        Complex.ofReal_eq_zero, coe_aeval_eq_eval] at hz
      exact h7.ne' hz
    · exact hcon z hz (by rw [aeval_conj, hz, map_zero]) him
  have hcoef : (D (fun x => x ^ 12) 7 1 10).coeff 7 = 79199208 := by
    rw [D, coeff_sub, coeff_P, coeff_P, iter_pow, iter_pow]
    norm_num [Nat.choose]
  have hdeg : (D (fun x => x ^ 12) 7 1 10).natDegree = 7 :=
    le_antisymm natDegree_D_le (le_natDegree_of_ne_zero (by rw [hcoef]; norm_num))
  set z₀ : ℂ := ⟨101968487673 / 10000000000, 11760839323 / 2000000000⟩ with hz₀
  have h1 := norm_eval_ge hdeg z₀ (h := 1968487673 / 10000000000) (by norm_num) fun z hz' => by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have := hz z hz'
    rw [Complex.sub_re, hz₀]
    simp only
    linarith
  rw [hcoef] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← Complex.normSq_eq_norm_sq, D, map_sub, aeval_P_pow, aeval_P_pow] at h2
  have e : ∀ c : ℝ, z₀ - c = ⟨101968487673 / 10000000000 - c, 11760839323 / 2000000000⟩ :=
    fun c => by apply Complex.ext <;> simp [hz₀]
  rw [e, e] at h2
  simp only [sum_range_succ, Finset.range_zero, sum_empty, Complex.normSq_apply, pow_succ, pow_zero,
    Nat.choose] at h2
  simp at h2
  norm_num at h2

end TaylorNonreal

#print axioms TaylorNonreal.conjecture1_even
#print axioms TaylorNonreal.conjecture1_odd
#print axioms TaylorNonreal.conjecture1
#print axioms TaylorNonreal.three_false
#print axioms TaylorNonreal.conjecture1_iff
#print axioms TaylorNonreal.log_concave_case
#print axioms TaylorNonreal.conjecture2_le_four
#print axioms TaylorNonreal.root_beyond
#print axioms TaylorNonreal.conjecture2_false
#print axioms TaylorNonreal.example_12
