import Mathlib

/-!
# Two conjectured bounds for Gauss-Legendre nodes fail for two nodes

O. Lopez Pouso and J. Segura, "Uniform relations between the Gauss-Legendre nodes and weights",
arXiv 2305.19128v3, Conjectures 3 and 7. Both upper bounds are false for `n = 2`.
-/

open Real intervalIntegral Polynomial

noncomputable section

namespace GaussLegendreTwo

/-- `x` and `w` are the nodes and the weights of Gauss-Legendre quadrature with `n` nodes on
`[-1, 1]`: the nodes increase, and the rule is exact for all polynomials of degree below `2n`.
The nodes `x_1, ..., x_n` of the paper are `x 0, ..., x (n - 1)` here. -/
structure IsGaussLegendre (n : ℕ) (x w : Fin n → ℝ) : Prop where
  mono : StrictMono x
  exact : ∀ p : ℝ[X], p.natDegree < 2 * n → ∫ t in (-1 : ℝ)..1, p.eval t = ∑ i, w i * p.eval (x i)

/-- The secondary intermediate nodes: `zbar_i = -1 + w_1 + ... + w_i`, for `i = 0, ..., n`. -/
def zbar {n : ℕ} (w : Fin n → ℝ) (i : ℕ) : ℝ := -1 + ∑ j : Fin n with j.val < i, w j

/-- The secondary nodes: `z_i = (zbar_(i-1) + zbar_i) / 2`. Here `i` counts from 0. -/
def z {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ := (zbar w i.val + zbar w (i.val + 1)) / 2

/-- The partial moments: `alpha_i = -2 (x_1 w_1 + ... + x_i w_i)`, for `i = 0, ..., n`. -/
def alpha {n : ℕ} (x w : Fin n → ℝ) (i : ℕ) : ℝ := -2 * ∑ j : Fin n with j.val < i, x j * w j

/-- `kappa = n + 1/2`. -/
def kappa (n : ℕ) : ℝ := n + 1 / 2

/-- The upper bound in Conjecture 3, for all nodes except a node 0. -/
def UpperBound3 (n : ℕ) : Prop :=
  ∀ x w : Fin n → ℝ, IsGaussLegendre n x w → ∀ i, x i ≠ 0 →
    x i / z w i - 1 < π ^ 2 / (12 * kappa n ^ 2)

/-- The upper bound in Conjecture 7, for `0 < i < n`. (For `i = 0` and `i = n` the quotient
is 0/0.) -/
def UpperBound7 (n : ℕ) : Prop :=
  ∀ x w : Fin n → ℝ, IsGaussLegendre n x w → ∀ i, 0 < i → i < n →
    alpha x w i / (1 - zbar w i ^ 2) - 1 < π ^ 2 / (12 * kappa n ^ 2)

/-- The two nodes `-1/√3` and `1/√3`. -/
def x2 : Fin 2 → ℝ := ![-(1 / √3), 1 / √3]

/-- The two weights 1 and 1. -/
def w2 : Fin 2 → ℝ := ![1, 1]

lemma inv_sqrt_three_sq : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by
  rw [div_pow, sq_sqrt (by norm_num)]; norm_num

/-- The two nodes are the zeros of the Legendre polynomial `P_2(x) = (3x² - 1)/2`. -/
theorem legendre_two_zeros (t : ℝ) : (3 * t ^ 2 - 1) / 2 = 0 ↔ t = x2 0 ∨ t = x2 1 := by
  have h := inv_sqrt_three_sq
  simp only [x2, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro ht
    have : (t + 1 / √3) * (t - 1 / √3) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> nlinarith

/-- These are the nodes and the weights of Gauss-Legendre quadrature with two nodes. -/
theorem isGaussLegendre_two : IsGaussLegendre 2 x2 w2 := by
  have hs : 0 < 1 / √3 := by positivity
  have h2 := inv_sqrt_three_sq
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x2]
  · intro p hp
    have he : ∀ t, p.eval t
        = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 + p.coeff 3 * t ^ 3 := by
      intro t
      rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
      simp [Finset.sum_range_succ]
    have hI : ∫ t in (-1 : ℝ)..1, p.eval t = 2 * p.coeff 0 + 2 / 3 * p.coeff 2 := by
      have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => p.coeff 0 * t
          + p.coeff 1 * t ^ 2 / 2 + p.coeff 2 * t ^ 3 / 3 + p.coeff 3 * t ^ 4 / 4)
          (p.eval t) t := by
        intro t _
        rw [he t]
        have h := ((((hasDerivAt_id' t).const_mul (p.coeff 0)).add
          (((hasDerivAt_pow 2 t).const_mul (p.coeff 1)).div_const 2)).add
          (((hasDerivAt_pow 3 t).const_mul (p.coeff 2)).div_const 3)).add
          (((hasDerivAt_pow 4 t).const_mul (p.coeff 3)).div_const 4)
        refine h.congr_deriv ?_
        push_cast
        ring
      rw [integral_eq_sub_of_hasDerivAt hd (p.continuous.intervalIntegrable _ _)]
      ring
    rw [hI, Fin.sum_univ_two, he, he]
    simp only [x2, w2, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-2 * p.coeff 2) * h2

/-- The rule with two nodes is unique. So the theorems below speak about the only case. -/
theorem unique_two {x w : Fin 2 → ℝ} (h : IsGaussLegendre 2 x w) : x = x2 ∧ w = w2 := by
  have hlt : x 0 < x 1 := h.mono (by decide)
  have e0 := h.exact 1 (by simp)
  have e1 := h.exact X (by simp)
  have e2 := h.exact (X ^ 2) (by simp)
  have e3 := h.exact (X ^ 3) (by simp)
  simp only [eval_one, eval_X, eval_pow, Fin.sum_univ_two, mul_one, integral_const, integral_id,
    integral_pow, smul_eq_mul] at e0 e1 e2 e3
  norm_num at e0 e1 e2 e3
  have hx : x 0 = -x 1 := by
    have h1 : w 0 * x 0 * ((x 0 - x 1) * (x 0 + x 1)) = 0 := by
      linear_combination (x 1 ^ 2) * e1 - e3
    have h2 : w 0 * x 0 ≠ 0 := by
      intro h0
      have h3 : w 1 * x 1 = 0 := by linarith
      have h4 : w 0 * x 0 * x 0 + w 1 * x 1 * x 1 = 2 / 3 := by linarith
      rw [h0, h3] at h4; norm_num at h4
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2) with h3 | h3 <;> linarith
  have hpos : 0 < x 1 := by linarith
  have hw : w 0 = w 1 := by
    rw [hx] at e1
    have : (w 1 - w 0) * x 1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3 <;> linarith
  have hw1 : w 1 = 1 := by linarith
  have hsq : x 1 ^ 2 = (1 / √3) ^ 2 := by
    rw [inv_sqrt_three_sq]; rw [hw, hw1, hx] at e2; linarith
  have hx1 : x 1 = 1 / √3 := (pow_left_inj₀ hpos.le (by positivity) two_ne_zero).1 hsq
  constructor <;> funext i <;> fin_cases i <;> simp [x2, w2, hx, hx1, hw, hw1]

/-- The bound for `n = 2` is `π²/75`, and it is smaller than `2/√3 - 1`. -/
theorem bound_two : π ^ 2 / (12 * kappa 2 ^ 2) = π ^ 2 / 75 ∧ π ^ 2 / 75 < 2 / √3 - 1 := by
  constructor
  · unfold kappa; norm_num
  · have h1 : π < 3.15 := pi_lt_d2
    have h2 : π ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ h1 pi_pos.le (by norm_num)
    have h3 : (1.154 : ℝ) / 2 < 1 / √3 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [inv_sqrt_three_sq]; norm_num
    have h4 : 2 / √3 = 2 * (1 / √3) := by ring
    rw [h4]; norm_num at h2 h3 ⊢; linarith

/-- For two nodes, the quotient of Conjecture 3 at the positive node is `2/√3`. -/
theorem quotient3_two : x2 1 / z w2 1 = 2 / √3 := by
  have h : z w2 1 = 1 / 2 := by
    simp [z, zbar, w2, Finset.sum_filter, Fin.sum_univ_two]
  rw [h]; simp [x2]; ring

/-- For two nodes, the quotient of Conjecture 7 at the centre is `2/√3` as well. -/
theorem quotient7_two : alpha x2 w2 1 / (1 - zbar w2 1 ^ 2) = 2 / √3 := by
  have h : zbar w2 1 = 0 := by
    simp [zbar, w2, Finset.sum_filter]
  rw [h]; simp [alpha, x2, w2, Finset.sum_filter]; ring

/-- The upper bound in Conjecture 3 is false for `n = 2`. -/
theorem not_upperBound3 : ¬ UpperBound3 2 := by
  intro h
  have h1 := h x2 w2 isGaussLegendre_two 1 (by simp [x2])
  rw [quotient3_two, bound_two.1] at h1
  linarith [bound_two.2]

/-- The upper bound in Conjecture 7 is false for `n = 2`. -/
theorem not_upperBound7 : ¬ UpperBound7 2 := by
  intro h
  have h1 := h x2 w2 isGaussLegendre_two 1 (by norm_num) (by norm_num)
  rw [quotient7_two, bound_two.1] at h1
  linarith [bound_two.2]

end GaussLegendreTwo

#print axioms GaussLegendreTwo.legendre_two_zeros
#print axioms GaussLegendreTwo.isGaussLegendre_two
#print axioms GaussLegendreTwo.unique_two
#print axioms GaussLegendreTwo.bound_two
#print axioms GaussLegendreTwo.not_upperBound3
#print axioms GaussLegendreTwo.not_upperBound7
