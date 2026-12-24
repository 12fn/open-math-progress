import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Lagrange

/-!
# Five real zeros are determined by the ratio vector, up to `x ↦ a x + b`

Let `p(x) = ∏ |x - r_k|^(m_k)` with `r_1 < ... < r_N` and `m_k > 0`. Each gap `(r_j, r_{j+1})`
contains exactly one critical point `x_j`. The numbers `σ_j = (x_j - r_j)/(r_{j+1} - r_j)` form the
ratio vector of `p` (A. Horwitz, JIPAM 9 (2008), Art. 76, Conjecture 2.2).

Main result `ratio_vector_five`: for `N = 5`, two such functions with the same `m` have the
same ratio vector if and only if `r' = a r + b` for some `a > 0` and `b`.

In Lean the indices start at 0: `r 0, ..., r 4`, `m 0, ..., m 4`, `σ 0, ..., σ 3`.
-/


/-! Stage 0: definitions, critical points, and the ratio vector is well defined. -/

namespace RatioFive
open Finset

/-- `p(x) = ∏ |x - r_k|^(m_k)`. -/
noncomputable def p {N : ℕ} (m r : Fin N → ℝ) (x : ℝ) : ℝ := ∏ k, |x - r k| ^ m k

/-- `σ` is the ratio vector of `p`: each `σ_j` lies in `(0,1)`, and the point
`x_j = r_j + σ_j (r_{j+1} - r_j)` is a critical point of `p`. In other words
`σ_j = (x_j - r_j)/(r_{j+1} - r_j)` for a critical point `x_j` in the gap `(r_j, r_{j+1})`. -/
def IsRatioVector {N : ℕ} (m r : Fin (N + 1) → ℝ) (σ : Fin N → ℝ) : Prop :=
  ∀ j, σ j ∈ Set.Ioo (0 : ℝ) 1 ∧
    deriv (p m r) (r j.castSucc + σ j * (r j.succ - r j.castSucc)) = 0

/-- Off the zeros, `p' = p · ∑ m_k/(x - r_k)`. -/
theorem hasDerivAt_p {N : ℕ} (m r : Fin N → ℝ) {x : ℝ} (hx : ∀ k, x ≠ r k) :
    HasDerivAt (p m r) (p m r x * ∑ k, m k / (x - r k)) x := by
  have e : ∀ y, (∀ k, y ≠ r k) → p m r y = Real.exp (∑ k, Real.log (y - r k) * m k) := by
    intro y hy
    rw [Real.exp_sum]
    refine prod_congr rfl fun k _ => ?_
    rw [Real.rpow_def_of_pos (abs_pos.2 (sub_ne_zero.2 (hy k))), Real.log_abs]
  have ev : p m r =ᶠ[nhds x] fun y => Real.exp (∑ k, Real.log (y - r k) * m k) := by
    have : ∀ᶠ y in nhds x, ∀ k, y ≠ r k :=
      Filter.eventually_all.2 fun k => isOpen_ne.mem_nhds (hx k)
    exact this.mono fun y hy => e y hy
  have h : HasDerivAt (fun y => ∑ k, Real.log (y - r k) * m k) (∑ k, 1 / (x - r k) * m k) x :=
    HasDerivAt.fun_sum fun k _ =>
      ((((hasDerivAt_id x).sub_const (r k)).log (sub_ne_zero.2 (hx k))).mul_const (m k))
  have h' := h.exp.congr_of_eventuallyEq ev
  have s : ∑ k, m k / (x - r k) = ∑ k, 1 / (x - r k) * m k :=
    sum_congr rfl fun k _ => by ring
  rw [e x hx, s]
  exact h'

theorem p_pos {N : ℕ} (m r : Fin N → ℝ) {x : ℝ} (hx : ∀ k, x ≠ r k) : 0 < p m r x :=
  prod_pos fun k _ => Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (hx k))) _

/-- Off the zeros, the critical points of `p` are the solutions of `∑ m_k/(x - r_k) = 0`. -/
theorem deriv_p_eq_zero_iff {N : ℕ} (m r : Fin N → ℝ) {x : ℝ} (hx : ∀ k, x ≠ r k) :
    deriv (p m r) x = 0 ↔ ∑ k, m k / (x - r k) = 0 := by
  rw [(hasDerivAt_p m r hx).deriv, mul_eq_zero, or_iff_right (p_pos m r hx).ne']

/-- The zeros are to the left or to the right of a given gap. -/
lemma gap {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : StrictMono r) (j : Fin N) (k : Fin (N + 1)) :
    r k ≤ r j.castSucc ∨ r j.succ ≤ r k := by
  rcases le_or_gt k j.castSucc with h | h
  · exact Or.inl (hr.monotone h)
  · exact Or.inr (hr.monotone (Fin.castSucc_lt_iff_succ_le.1 h))

lemma ne_of_gap {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : StrictMono r) {j : Fin N} {x : ℝ}
    (hx : x ∈ Set.Ioo (r j.castSucc) (r j.succ)) (k : Fin (N + 1)) : x ≠ r k := by
  rcases gap hr j k with h | h
  · exact (h.trans_lt hx.1).ne'
  · exact (hx.2.trans_le h).ne

lemma point_mem {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    a + t * (b - a) ∈ Set.Ioo a b := by
  have h := sub_pos.2 hab
  constructor <;> nlinarith [mul_pos ht.1 h, mul_pos (sub_pos.2 ht.2) h]

/-- Each gap contains exactly one critical point. -/
theorem existsUnique_critical {N : ℕ} {m r : Fin (N + 1) → ℝ} (hm : ∀ k, 0 < m k)
    (hr : StrictMono r) (j : Fin N) :
    ∃! x, x ∈ Set.Ioo (r j.castSucc) (r j.succ) ∧ deriv (p m r) x = 0 := by
  have hlt : r j.castSucc < r j.succ := hr Fin.castSucc_lt_succ
  have zero : ∀ i, p m r (r i) = 0 := fun i =>
    prod_eq_zero (mem_univ i) (by rw [sub_self, abs_zero, Real.zero_rpow (hm i).ne'])
  have cont : Continuous (p m r) := continuous_finsetProd _ fun k _ =>
    ((continuous_id.sub continuous_const).abs).rpow_const fun _ => Or.inr (hm k).le
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt cont.continuousOn
    ((zero _).trans (zero _).symm)
  have anti : ∀ x ∈ Set.Ioo (r j.castSucc) (r j.succ), ∀ y ∈ Set.Ioo (r j.castSucc) (r j.succ),
      x < y → ∑ k, m k / (y - r k) < ∑ k, m k / (x - r k) := by
    intro x hx y hy hxy
    refine sum_lt_sum_of_nonempty ⟨0, mem_univ _⟩ fun k _ => ?_
    rcases gap hr j k with h | h
    · exact div_lt_div_of_pos_left (hm k) (by linarith [hx.1]) (by linarith)
    · have := div_lt_div_of_pos_left (hm k) (show 0 < r k - y by linarith [hy.2])
        (show r k - y < r k - x by linarith)
      rw [← neg_sub (r k) y, ← neg_sub (r k) x, div_neg, div_neg]
      linarith
  refine ⟨c, ⟨hc, hc0⟩, fun y ⟨hy, hy0⟩ => ?_⟩
  rw [deriv_p_eq_zero_iff m r (ne_of_gap hr hc)] at hc0
  rw [deriv_p_eq_zero_iff m r (ne_of_gap hr hy)] at hy0
  rcases lt_trichotomy y c with h | h | h
  · exact absurd (anti y hy c hc h) (by rw [hc0, hy0]; exact lt_irrefl _)
  · exact h
  · exact absurd (anti c hc y hy h) (by rw [hc0, hy0]; exact lt_irrefl _)

/-- Every such `p` has exactly one ratio vector. -/
theorem existsUnique_ratioVector {N : ℕ} {m r : Fin (N + 1) → ℝ} (hm : ∀ k, 0 < m k)
    (hr : StrictMono r) : ∃! σ, IsRatioVector m r σ := by
  have hlt : ∀ j : Fin N, r j.castSucc < r j.succ := fun j => hr Fin.castSucc_lt_succ
  choose x hx hu using fun j => existsUnique_critical hm hr j
  have hd : ∀ j : Fin N, r j.succ - r j.castSucc ≠ 0 := fun j => (sub_pos.2 (hlt j)).ne'
  refine ⟨fun j : Fin N => (x j - r j.castSucc) / (r j.succ - r j.castSucc), fun j => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact div_pos (sub_pos.2 (hx j).1.1) (sub_pos.2 (hlt j))
  · rw [div_lt_one (sub_pos.2 (hlt j))]; linarith [(hx j).1.2]
  · rw [div_mul_cancel₀ _ (hd j), add_sub_cancel]; exact (hx j).2
  · intro σ hσ
    funext j
    have := hu j _ ⟨point_mem (hlt j) (hσ j).1, (hσ j).2⟩
    rw [eq_div_iff (hd j), ← this]; ring

/-- The ratio vector does not change under `x ↦ a x + b`, `a > 0`. -/
theorem IsRatioVector.affine {N : ℕ} {m r r' : Fin (N + 1) → ℝ} {σ : Fin N → ℝ}
    (hr : StrictMono r) (h : IsRatioVector m r σ) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ k, r' k = a * r k + b) : IsRatioVector m r' σ := by
  have hr' : StrictMono r' := fun i j hij => by
    rw [hab, hab]; linarith [mul_lt_mul_of_pos_left (hr hij) ha]
  have hlt : ∀ j : Fin N, r j.castSucc < r j.succ := fun j => hr Fin.castSucc_lt_succ
  have hlt' : ∀ j : Fin N, r' j.castSucc < r' j.succ := fun j => hr' Fin.castSucc_lt_succ
  refine fun j => ⟨(h j).1, ?_⟩
  have h0 := (h j).2
  rw [deriv_p_eq_zero_iff m r (ne_of_gap hr (point_mem (hlt j) (h j).1))] at h0
  rw [deriv_p_eq_zero_iff m r' (ne_of_gap hr' (point_mem (hlt' j) (h j).1))]
  calc _ = a⁻¹ * ∑ k, m k / (r j.castSucc + σ j * (r j.succ - r j.castSucc) - r k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [hab, hab, hab, show a * r j.castSucc + b + σ j * (a * r j.succ + b -
          (a * r j.castSucc + b)) - (a * r k + b) =
          a * (r j.castSucc + σ j * (r j.succ - r j.castSucc) - r k) by ring]
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    _ = 0 := by rw [h0, mul_zero]
end RatioFive


/-! Stage 1: partial fractions. -/

namespace RatioFive
open Polynomial Finset

/-- Residue formula: if `∑ m_k/(x_j - r_k) = 0` for `N` different points `x_j`, then
`m_k ∏_{i≠k} (r_k - r_i) = n ∏_j (r_k - x_j)`, `n = ∑ m_i`. -/
theorem residue {N : ℕ} (m r : Fin (N + 1) → ℝ) (x : Fin N → ℝ) (hx : Function.Injective x)
    (hne : ∀ j k, x j ≠ r k) (h0 : ∀ j, ∑ k, m k / (x j - r k) = 0) (k : Fin (N + 1)) :
    m k * ∏ i ∈ univ.erase k, (r k - r i) = (∑ i, m i) * ∏ j, (r k - x j) := by
  classical
  let A : Fin (N + 1) → ℝ[X] := fun k => ∏ i ∈ univ.erase k, (X - C (r i))
  let B : ℝ[X] := ∏ j, (X - C (x j))
  have hA : ∀ k, (A k).Monic := fun k => monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hB : B.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have dA : ∀ k, (A k).degree = N := by
    intro k
    rw [degree_eq_natDegree (hA k).ne_zero, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have dB : B.degree = N := by
    rw [degree_eq_natDegree hB.ne_zero, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have key : ∑ k, C (m k) * A k = C (∑ i, m i) * B := by
    refine eq_of_degree_sub_lt_of_eval_index_eq univ (v := x) hx.injOn ?_ ?_
    · have : ∑ k, C (m k) * A k - C (∑ i, m i) * B = ∑ k, m k • (A k - B) := by
        simp only [map_sum, sum_mul, smul_eq_C_mul, mul_sub, sum_sub_distrib]
      rw [this, ← mem_degreeLT]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [mem_degreeLT]
      have := degree_sub_lt_left ((dA i).trans dB.symm) (hA i).ne_zero
        ((hA i).leadingCoeff.trans hB.leadingCoeff.symm)
      simpa [dA i] using this
    · intro j _
      have hBj : B.eval (x j) = 0 := by
        simp only [B, eval_prod]
        exact prod_eq_zero (mem_univ j) (by simp)
      have hAj : ∀ k, (A k).eval (x j) = (∏ i, (x j - r i)) / (x j - r k) := by
        intro k
        rw [← mul_prod_erase univ _ (mem_univ k), mul_div_cancel_left₀ _ (sub_ne_zero.2 (hne j k))]
        simp [A, eval_prod]
      simp only [eval_finsetSum, eval_mul, eval_C, hBj, hAj, mul_zero]
      calc _ = (∏ i, (x j - r i)) * ∑ k, m k / (x j - r k) := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h0 j, mul_zero]
  have := congrArg (eval (r k)) key
  simp only [eval_finsetSum, eval_mul, eval_C] at this
  rw [sum_eq_single k] at this
  · simpa [A, B, eval_prod] using this
  · intro i _ hik
    have : (A i).eval (r k) = 0 := by
      simp only [A, eval_prod]
      exact prod_eq_zero (mem_erase.2 ⟨hik.symm, mem_univ k⟩) (by simp)
    rw [this, mul_zero]
  · simp
end RatioFive


/-! Stage 2: the shape `(s, z, w)` is determined by the ratios and by (E1), (E2), (E4). -/

namespace RatioFive

/-- Right side of (E1), that is `m₁/n`, with `q = s/(1+z)` and `v = w/(1+q)`. -/
noncomputable def E1 (σ₁ σ₂ σ₃ σ₄ s z w : ℝ) : ℝ :=
  σ₁ * ((s + σ₂) / (s + 1)) * ((s + 1 + σ₃ * z) / (s + 1 + z)) *
    ((1 + σ₄ * (w / (1 + s / (1 + z)))) / (1 + w / (1 + s / (1 + z))))

/-- Right side of (E2), that is `m₂/n`. -/
noncomputable def E2 (σ₁ σ₂ σ₃ σ₄ z w : ℝ) : ℝ :=
  (1 - σ₁) * σ₂ * ((1 + σ₃ * z) / (1 + z)) * ((1 + σ₄ * w) / (1 + w))

/-- Right side of (E4), that is `m₄/n`, with `q = s/(1+z)`. -/
noncomputable def E4 (σ₁ σ₂ σ₃ σ₄ s z : ℝ) : ℝ :=
  (1 - σ₃) * σ₄ * ((z + 1 - σ₂) / (z + 1)) *
    ((1 + (1 - σ₁) * (s / (1 + z))) / (1 + s / (1 + z)))

/-- `(1 + θy)/(1 + y)` is strictly decreasing in `y > 0` for `θ < 1`. -/
lemma factor_lt {θ a b : ℝ} (hθ : θ < 1) (ha : 0 < a) (hab : a < b) :
    (1 + θ * b) / (1 + b) < (1 + θ * a) / (1 + a) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hθ) (sub_pos.2 hab)]

lemma factor_pos {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) : 0 < (1 + θ * a) / (1 + a) := by
  positivity

lemma factor_le_iff {θ a b : ℝ} (hθ : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    (1 + θ * b) / (1 + b) < (1 + θ * a) / (1 + a) ↔ a < b := by
  constructor
  · intro h
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h' | h'
    · exact absurd (factor_lt hθ hb h') (not_lt.2 h.le)
    · subst h'; exact lt_irrefl _ h
  · exact factor_lt hθ ha

/-- The key step. If (E4) has the same value at `(s, z)` and `(s', z')` and `z < z'`, then the
product of the first two factors of (E1) is strictly larger at `(s', z')`.
Reason: that product is the mean, with weights `1 - σ₃` and `σ₃`, of
`(s+σ₂)/(s+1+z)` and `(s+σ₂)/(s+1)`; the value in (E4) is the mean, with weights
`σ₁` and `1 - σ₁`, of `1 - (s+σ₂)/(s+1+z)` and `(z+1-σ₂)/(z+1)`. -/
lemma key {σ₁ σ₂ σ₃ s z s' z' : ℝ} (h1 : 0 < σ₁) (h1' : σ₁ < 1) (h2 : 0 < σ₂) (h2' : σ₂ < 1)
    (h3 : 0 < σ₃) (h3' : σ₃ < 1) (hs : 0 < s) (hz : 0 < z) (hs' : 0 < s') (hzz : z < z')
    (h : (z + 1 - σ₂) / (z + 1) * ((1 + (1 - σ₁) * (s / (1 + z))) / (1 + s / (1 + z))) =
      (z' + 1 - σ₂) / (z' + 1) * ((1 + (1 - σ₁) * (s' / (1 + z'))) / (1 + s' / (1 + z')))) :
    (s + σ₂) / (s + 1) * ((s + 1 + σ₃ * z) / (s + 1 + z)) <
      (s' + σ₂) / (s' + 1) * ((s' + 1 + σ₃ * z') / (s' + 1 + z')) := by
  have hz' : 0 < z' := hz.trans hzz
  have e4 : ∀ s z : ℝ, 0 < s → 0 < z →
      (z + 1 - σ₂) / (z + 1) * ((1 + (1 - σ₁) * (s / (1 + z))) / (1 + s / (1 + z))) =
      σ₁ * (1 - (s + σ₂) / (s + 1 + z)) + (1 - σ₁) * ((z + 1 - σ₂) / (z + 1)) := by
    intro s z hs hz
    have : 1 + z + s ≠ 0 := by positivity
    have : s + 1 + z ≠ 0 := by positivity
    field_simp
    ring
  have e1 : ∀ s z : ℝ, 0 < s → 0 < z →
      (s + σ₂) / (s + 1) * ((s + 1 + σ₃ * z) / (s + 1 + z)) =
      (1 - σ₃) * ((s + σ₂) / (s + 1 + z)) + σ₃ * ((s + σ₂) / (s + 1)) := by
    intro s z hs hz
    field_simp
    ring
  rw [e4 s z hs hz, e4 s' z' hs' hz'] at h
  rw [e1 s z hs hz, e1 s' z' hs' hz']
  have a : (z + 1 - σ₂) / (z + 1) < (z' + 1 - σ₂) / (z' + 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos h2 (sub_pos.2 hzz)]
  have b : (s + σ₂) / (s + 1 + z) < (s' + σ₂) / (s' + 1 + z') := by
    have := mul_pos (sub_pos.2 h1') (sub_pos.2 a)
    have h5 : 0 < σ₁ * ((s' + σ₂) / (s' + 1 + z') - (s + σ₂) / (s + 1 + z)) := by linarith
    linarith [(mul_pos_iff_of_pos_left h1).1 h5]
  have ss : s < s' := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at b
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 h2').le, mul_nonneg (sub_nonneg.2 hc) hz.le,
      mul_pos (sub_pos.2 hzz) (add_pos hs h2)]
  have c : (s + σ₂) / (s + 1) < (s' + σ₂) / (s' + 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.2 h2') (sub_pos.2 ss)]
  have := mul_lt_mul_of_pos_left b (sub_pos.2 h3')
  have := mul_lt_mul_of_pos_left c h3
  linarith

section
variable {σ₁ σ₂ σ₃ σ₄ s z w s' z' w' : ℝ}

/-- Two shapes with the same (E1), (E2), (E4) cannot have `z < z'`. -/
lemma not_lt_z (h1 : 0 < σ₁) (h1' : σ₁ < 1) (h2 : 0 < σ₂) (h2' : σ₂ < 1)
    (h3 : 0 < σ₃) (h3' : σ₃ < 1) (h4 : 0 < σ₄) (h4' : σ₄ < 1)
    (hs : 0 < s) (hz : 0 < z) (hw : 0 < w) (hs' : 0 < s') (hz' : 0 < z') (hw' : 0 < w')
    (e1 : E1 σ₁ σ₂ σ₃ σ₄ s z w = E1 σ₁ σ₂ σ₃ σ₄ s' z' w')
    (e2 : E2 σ₁ σ₂ σ₃ σ₄ z w = E2 σ₁ σ₂ σ₃ σ₄ z' w')
    (e4 : E4 σ₁ σ₂ σ₃ σ₄ s z = E4 σ₁ σ₂ σ₃ σ₄ s' z') : ¬ z < z' := by
  intro hzz
  have k1 : 0 < 1 - σ₁ := sub_pos.2 h1'
  have k3 : 0 < 1 - σ₃ := sub_pos.2 h3'
  simp only [E1, E2, E4, mul_assoc] at e1 e2 e4
  replace e1 := mul_left_cancel₀ h1.ne' e1
  replace e2 := mul_left_cancel₀ h2.ne' (mul_left_cancel₀ k1.ne' e2)
  replace e4 := mul_left_cancel₀ h4.ne' (mul_left_cancel₀ k3.ne' e4)
  -- (E2): `w` goes down
  have ww : w' < w := by
    rw [← factor_le_iff h4' hw' hw]
    have a := factor_lt h3' hz hzz
    have p := factor_pos h3 hz'
    have p' := factor_pos h4 hw
    by_contra hc
    have := mul_lt_mul_of_pos_right a p'
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) p.le
    linarith
  -- (E4): `q` goes up
  have hq : 0 < s / (1 + z) := by positivity
  have hq' : 0 < s' / (1 + z') := by positivity
  have qq : s / (1 + z) < s' / (1 + z') := by
    rw [← factor_le_iff (θ := 1 - σ₁) (by linarith) hq hq']
    have a : (z + 1 - σ₂) / (z + 1) < (z' + 1 - σ₂) / (z' + 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_pos h2 (sub_pos.2 hzz)]
    have p : 0 < (z + 1 - σ₂) / (z + 1) := div_pos (by linarith) (by linarith)
    have p' := factor_pos k1 hq'
    by_contra hc
    have := mul_lt_mul_of_pos_right a p'
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) p.le
    linarith
  -- so `v` goes down and the last factor of (E1) goes up
  have hv' : 0 < w' / (1 + s' / (1 + z')) := by positivity
  have hv : 0 < w / (1 + s / (1 + z)) := by positivity
  have vv : w' / (1 + s' / (1 + z')) < w / (1 + s / (1 + z)) :=
    div_lt_div₀ ww (by linarith) hw.le (by linarith)
  have f := factor_lt h4' hv' vv
  have g := key h1 h1' h2 h2' h3 h3' hs hz hs' hzz e4
  have pos : 0 < (s + σ₂) / (s + 1) * ((s + 1 + σ₃ * z) / (s + 1 + z)) := by positivity
  have := mul_lt_mul'' g f pos.le (factor_pos h4 hv).le
  simp only [mul_assoc] at this
  exact absurd e1 this.ne

/-- **Uniqueness of the shape.** For given ratios in `(0,1)`, the numbers
`m₁/n`, `m₂/n`, `m₄/n` determine `(s, z, w)`. -/
theorem shape_unique (h1 : 0 < σ₁) (h1' : σ₁ < 1) (h2 : 0 < σ₂) (h2' : σ₂ < 1)
    (h3 : 0 < σ₃) (h3' : σ₃ < 1) (h4 : 0 < σ₄) (h4' : σ₄ < 1)
    (hs : 0 < s) (hz : 0 < z) (hw : 0 < w) (hs' : 0 < s') (hz' : 0 < z') (hw' : 0 < w')
    (e1 : E1 σ₁ σ₂ σ₃ σ₄ s z w = E1 σ₁ σ₂ σ₃ σ₄ s' z' w')
    (e2 : E2 σ₁ σ₂ σ₃ σ₄ z w = E2 σ₁ σ₂ σ₃ σ₄ z' w')
    (e4 : E4 σ₁ σ₂ σ₃ σ₄ s z = E4 σ₁ σ₂ σ₃ σ₄ s' z') : s = s' ∧ z = z' ∧ w = w' := by
  have a := not_lt_z h1 h1' h2 h2' h3 h3' h4 h4' hs hz hw hs' hz' hw' e1 e2 e4
  have b := not_lt_z h1 h1' h2 h2' h3 h3' h4 h4' hs' hz' hw' hs hz hw e1.symm e2.symm e4.symm
  obtain rfl : z = z' := le_antisymm (not_lt.1 b) (not_lt.1 a)
  have k1 : 0 < 1 - σ₁ := sub_pos.2 h1'
  have k3 : 0 < 1 - σ₃ := sub_pos.2 h3'
  have p : 0 < (z + 1 - σ₂) / (z + 1) := div_pos (by linarith) (by linarith)
  simp only [E2, E4, mul_assoc] at e2 e4
  replace e2 := mul_left_cancel₀ (factor_pos h3 hz).ne'
    (mul_left_cancel₀ h2.ne' (mul_left_cancel₀ k1.ne' e2))
  replace e4 := mul_left_cancel₀ p.ne' (mul_left_cancel₀ h4.ne' (mul_left_cancel₀ k3.ne' e4))
  have hq : 0 < s / (1 + z) := by positivity
  have hq' : 0 < s' / (1 + z) := by positivity
  have inj : ∀ {θ a b : ℝ}, θ < 1 → 0 < a → 0 < b →
      (1 + θ * a) / (1 + a) = (1 + θ * b) / (1 + b) → a = b := by
    intro θ a b hθ ha hb h
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h (factor_lt hθ ha h').ne'
    · exact h'
    · exact absurd h (factor_lt hθ hb h').ne
  refine ⟨?_, rfl, inj h4' hw hw' e2⟩
  have := inj (θ := 1 - σ₁) (by linarith) hq hq' e4
  exact (div_left_inj' (by positivity)).1 this

end
end RatioFive


/-! Stage 3: the theorem in terms of zeros. -/

namespace RatioFive
open Finset

/-- (E1), (E2), (E4) for five zeros, with `s = d₁/d₂`, `z = d₃/d₂`, `w = d₄/(d₂+d₃)`,
where `d₁, ..., d₄` are the gaps. -/
theorem equations {m r : Fin 5 → ℝ} {σ : Fin 4 → ℝ} (hm : ∀ k, 0 < m k) (hr : StrictMono r)
    (h : IsRatioVector m r σ) {d₁ d₂ d₃ d₄ : ℝ} (h₁ : d₁ = r 1 - r 0) (h₂ : d₂ = r 2 - r 1)
    (h₃ : d₃ = r 3 - r 2) (h₄ : d₄ = r 4 - r 3) :
    m 0 / ∑ k, m k = E1 (σ 0) (σ 1) (σ 2) (σ 3) (d₁ / d₂) (d₃ / d₂) (d₄ / (d₂ + d₃)) ∧
    m 1 / ∑ k, m k = E2 (σ 0) (σ 1) (σ 2) (σ 3) (d₃ / d₂) (d₄ / (d₂ + d₃)) ∧
    m 3 / ∑ k, m k = E4 (σ 0) (σ 1) (σ 2) (σ 3) (d₁ / d₂) (d₃ / d₂) := by
  have p₁ : 0 < d₁ := h₁ ▸ sub_pos.2 (hr (by decide))
  have p₂ : 0 < d₂ := h₂ ▸ sub_pos.2 (hr (by decide))
  have p₃ : 0 < d₃ := h₃ ▸ sub_pos.2 (hr (by decide))
  have p₄ : 0 < d₄ := h₄ ▸ sub_pos.2 (hr (by decide))
  have r1 : r 1 = r 0 + d₁ := by linarith
  have r2 : r 2 = r 0 + d₁ + d₂ := by linarith
  have r3 : r 3 = r 0 + d₁ + d₂ + d₃ := by linarith
  have r4 : r 4 = r 0 + d₁ + d₂ + d₃ + d₄ := by linarith
  have hn : 0 < ∑ k, m k := sum_pos (fun k _ => hm k) ⟨0, mem_univ _⟩
  have hlt : ∀ j : Fin 4, r j.castSucc < r j.succ := fun j => hr Fin.castSucc_lt_succ
  let x : Fin 4 → ℝ := fun j => r j.castSucc + σ j * (r j.succ - r j.castSucc)
  have hx : ∀ j, x j ∈ Set.Ioo (r j.castSucc) (r j.succ) := fun j => point_mem (hlt j) (h j).1
  have hxm : StrictMono x := fun i j hij =>
    (hx i).2.trans_le ((hr.monotone (Fin.succ_le_castSucc_iff.2 hij)).trans (hx j).1.le)
  have res := residue m r x hxm.injective (fun j k => ne_of_gap hr (hx j) k)
    (fun j => (deriv_p_eq_zero_iff m r (ne_of_gap hr (hx j))).1 (h j).2)
  have x0 : x 0 = r 0 + σ 0 * (r 1 - r 0) := rfl
  have x1 : x 1 = r 1 + σ 1 * (r 2 - r 1) := rfl
  have x2 : x 2 = r 2 + σ 2 * (r 3 - r 2) := rfl
  have x3 : x 3 = r 3 + σ 3 * (r 4 - r 3) := rfl
  have R0 := res 0
  have R1 := res 1
  have R3 := res 3
  generalize (∑ k, m k) = n at *
  rw [show univ.erase (0 : Fin 5) = {1, 2, 3, 4} by decide] at R0
  rw [show univ.erase (1 : Fin 5) = {0, 2, 3, 4} by decide] at R1
  rw [show univ.erase (3 : Fin 5) = {0, 1, 2, 4} by decide] at R3
  simp only [Fin.prod_univ_four, x0, x1, x2, x3, r1, r2, r3, r4] at R0 R1 R3
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_singleton] at R0 R1 R3
  simp only [r1, r2, r3, r4] at R0 R1 R3
  refine ⟨?_, ?_, ?_⟩
  · have : m 0 / n = (σ 0 * d₁ * (d₁ + σ 1 * d₂) * (d₁ + d₂ + σ 2 * d₃) *
        (d₁ + d₂ + d₃ + σ 3 * d₄)) /
        (d₁ * (d₁ + d₂) * (d₁ + d₂ + d₃) * (d₁ + d₂ + d₃ + d₄)) := by
      rw [div_eq_div_iff hn.ne' (by positivity)]; linear_combination R0
    rw [this, E1]
    have : d₂ + d₃ + d₁ ≠ 0 := by positivity
    have : d₂ + d₃ + d₁ + d₄ ≠ 0 := by positivity
    field_simp
    ring
  · have : m 1 / n = ((1 - σ 0) * d₁ * (σ 1 * d₂) * (d₂ + σ 2 * d₃) * (d₂ + d₃ + σ 3 * d₄)) /
        (d₁ * d₂ * (d₂ + d₃) * (d₂ + d₃ + d₄)) := by
      rw [div_eq_div_iff hn.ne' (by positivity)]; linear_combination -R1
    rw [this, E2]
    field_simp
  · have : m 3 / n = ((d₂ + d₃ + (1 - σ 0) * d₁) * (d₃ + (1 - σ 1) * d₂) * ((1 - σ 2) * d₃) *
        (σ 3 * d₄)) / ((d₁ + d₂ + d₃) * (d₂ + d₃) * d₃ * d₄) := by
      rw [div_eq_div_iff hn.ne' (by positivity)]; linear_combination -R3
    rw [this, E4]
    have : d₂ + d₃ + d₁ ≠ 0 := by positivity
    field_simp
    ring

/-- **Theorem 1.** Let `m_1, ..., m_5 > 0`, and let `r_1 < ... < r_5` and `r'_1 < ... < r'_5`.
If `∏ |x - r_k|^(m_k)` and `∏ |x - r'_k|^(m_k)` have the same ratio vector, then
`r'_k = a r_k + b` for some `a > 0` and `b`. -/
theorem ratio_vector_five_affine {m r r' : Fin 5 → ℝ} {σ : Fin 4 → ℝ} (hm : ∀ k, 0 < m k)
    (hr : StrictMono r) (hr' : StrictMono r')
    (h : IsRatioVector m r σ) (h' : IsRatioVector m r' σ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ k, r' k = a * r k + b := by
  obtain ⟨e1, e2, e4⟩ := equations hm hr h rfl rfl rfl rfl
  obtain ⟨e1', e2', e4'⟩ := equations hm hr' h' rfl rfl rfl rfl
  have p₁ : 0 < r 1 - r 0 := sub_pos.2 (hr (by decide))
  have p₂ : 0 < r 2 - r 1 := sub_pos.2 (hr (by decide))
  have p₃ : 0 < r 3 - r 2 := sub_pos.2 (hr (by decide))
  have p₄ : 0 < r 4 - r 3 := sub_pos.2 (hr (by decide))
  have q₁ : 0 < r' 1 - r' 0 := sub_pos.2 (hr' (by decide))
  have q₂ : 0 < r' 2 - r' 1 := sub_pos.2 (hr' (by decide))
  have q₃ : 0 < r' 3 - r' 2 := sub_pos.2 (hr' (by decide))
  have q₄ : 0 < r' 4 - r' 3 := sub_pos.2 (hr' (by decide))
  obtain ⟨hs, hz, hw⟩ := shape_unique (h 0).1.1 (h 0).1.2 (h 1).1.1 (h 1).1.2 (h 2).1.1 (h 2).1.2
    (h 3).1.1 (h 3).1.2 (div_pos p₁ p₂) (div_pos p₃ p₂) (div_pos p₄ (add_pos p₂ p₃))
    (div_pos q₁ q₂) (div_pos q₃ q₂) (div_pos q₄ (add_pos q₂ q₃))
    (e1.symm.trans e1') (e2.symm.trans e2') (e4.symm.trans e4')
  obtain ⟨a, ha⟩ : ∃ a, a = (r' 2 - r' 1) / (r 2 - r 1) := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ div_pos q₂ p₂
  have g₂ : r' 2 - r' 1 = a * (r 2 - r 1) := by rw [ha, div_mul_cancel₀ _ p₂.ne']
  have g₁ : r' 1 - r' 0 = a * (r 1 - r 0) := by
    rw [div_eq_div_iff p₂.ne' q₂.ne', g₂] at hs
    exact mul_right_cancel₀ p₂.ne' (by linear_combination -hs)
  have g₃ : r' 3 - r' 2 = a * (r 3 - r 2) := by
    rw [div_eq_div_iff p₂.ne' q₂.ne', g₂] at hz
    exact mul_right_cancel₀ p₂.ne' (by linear_combination -hz)
  have g₄ : r' 4 - r' 3 = a * (r 4 - r 3) := by
    rw [div_eq_div_iff (add_pos p₂ p₃).ne' (add_pos q₂ q₃).ne', g₂, g₃] at hw
    exact mul_right_cancel₀ (add_pos p₂ p₃).ne' (by linear_combination -hw)
  refine ⟨a, r' 0 - a * r 0, a0, fun k => ?_⟩
  fin_cases k
  · show r' 0 = a * r 0 + (r' 0 - a * r 0); ring
  · show r' 1 = a * r 1 + (r' 0 - a * r 0); linarith
  · show r' 2 = a * r 2 + (r' 0 - a * r 0); linarith
  · show r' 3 = a * r 3 + (r' 0 - a * r 0); linarith
  · show r' 4 = a * r 4 + (r' 0 - a * r 0); linarith

/-- Both directions: for five zeros and the same `m`, the ratio vectors agree if and only if
the zeros are related by `x ↦ a x + b` with `a > 0`. (By `existsUnique_ratioVector` each function
has exactly one ratio vector, so "there is a common one" means "they are equal".) -/
theorem ratio_vector_five {m r r' : Fin 5 → ℝ} (hm : ∀ k, 0 < m k)
    (hr : StrictMono r) (hr' : StrictMono r') :
    (∃ σ, IsRatioVector m r σ ∧ IsRatioVector m r' σ) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ k, r' k = a * r k + b := by
  constructor
  · rintro ⟨σ, h, h'⟩
    exact ratio_vector_five_affine hm hr hr' h h'
  · rintro ⟨a, b, ha, hab⟩
    obtain ⟨σ, h, -⟩ := existsUnique_ratioVector hm hr
    exact ⟨σ, h, h.affine hr ha hab⟩

/-- The printed form of Conjecture 2.2 for `N = 5`: if the first two zeros are `-1` and `0` for both
functions and the ratio vectors agree, then the zeros agree. -/
theorem conjecture_2_2_five {m r r' : Fin 5 → ℝ} {σ : Fin 4 → ℝ} (hm : ∀ k, 0 < m k)
    (hr : StrictMono r) (hr' : StrictMono r') (h0 : r 0 = -1) (h1 : r 1 = 0)
    (h0' : r' 0 = -1) (h1' : r' 1 = 0)
    (h : IsRatioVector m r σ) (h' : IsRatioVector m r' σ) : r = r' := by
  obtain ⟨a, b, -, hab⟩ := ratio_vector_five_affine hm hr hr' h h'
  have e0 := hab 0
  have e1 := hab 1
  rw [h0, h0'] at e0
  rw [h1, h1'] at e1
  have hb : b = 0 := by linarith
  have ha : a = 1 := by linarith
  funext k
  rw [hab k, ha, hb]; ring

end RatioFive

#print axioms RatioFive.existsUnique_ratioVector
#print axioms RatioFive.shape_unique
#print axioms RatioFive.ratio_vector_five_affine
#print axioms RatioFive.ratio_vector_five
#print axioms RatioFive.conjecture_2_2_five
