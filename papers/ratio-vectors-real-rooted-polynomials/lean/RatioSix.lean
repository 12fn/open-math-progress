import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Six simple zeros are not determined by the ratio vector

Let `p(x) = ∏ |x - r_k|^(m_k)` with `r_1 < ... < r_N` and `m_k > 0`. Each gap `(r_j, r_{j+1})`
contains exactly one critical point `x_j`. The numbers `σ_j = (x_j - r_j)/(r_{j+1} - r_j)` form the
ratio vector of `p` (A. Horwitz, JIPAM 9 (2008), Art. 76, Conjecture 2.2).

Main result `ratio_vector_six`: for `N = 6` and `m = (1,1,1,1,1,1)` there are two different
functions of this kind, both with `r_1 = -1` and `r_2 = 0`, that have the same ratio vector
`(1/3, 20/39, 1/2, 19/39, 2/3)`. So the printed Conjecture 2.2 fails for `N = 6`
(`not_conjecture_2_2_six`). `ratio_vector_six_polynomial` says the same for polynomials.

The definitions `p` and `IsRatioVector` and the lemmas of Stage 0 are those of `RatioFive.lean`,
word for word. In Lean the indices start at 0: `r 0, ..., r 5`, `σ 0, ..., σ 4`.
-/


/-! Stage 0: definitions and critical points, as in `RatioFive.lean`. -/

namespace RatioSix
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

/-! Stage 1: the symmetric sextic with the zeros `±Z₁, ±Z₂, ±Z₃`. -/

/-- If `3 (y - X²)(y - Y²)` is the derivative of `(y - Z₁²)(y - Z₂²)(y - Z₃²)`, written as two
equations between coefficients, then `X` is a critical point of `∏ (x² - Z_i²)`. -/
lemma sum_eq_zero {X Y Z₁ Z₂ Z₃ : ℝ} (h1 : X ≠ Z₁) (h1' : X ≠ -Z₁) (h2 : X ≠ Z₂) (h2' : X ≠ -Z₂)
    (h3 : X ≠ Z₃) (h3' : X ≠ -Z₃)
    (hs : 3 * (X ^ 2 + Y ^ 2) = 2 * (Z₁ ^ 2 + Z₂ ^ 2 + Z₃ ^ 2))
    (hp : 3 * (X ^ 2 * Y ^ 2) = Z₁ ^ 2 * Z₂ ^ 2 + Z₁ ^ 2 * Z₃ ^ 2 + Z₂ ^ 2 * Z₃ ^ 2) :
    1 / (X - -Z₃) + 1 / (X - -Z₂) + 1 / (X - -Z₁) + 1 / (X - Z₁) + 1 / (X - Z₂) + 1 / (X - Z₃)
      = 0 := by
  have pair : ∀ Z, X ≠ Z → X ≠ -Z →
      1 / (X - -Z) + 1 / (X - Z) = 2 * X / (X ^ 2 - Z ^ 2) ∧ X ^ 2 - Z ^ 2 ≠ 0 := by
    intro Z h h'
    have a : X - Z ≠ 0 := sub_ne_zero.2 h
    have b : X - -Z ≠ 0 := sub_ne_zero.2 h'
    have e : X ^ 2 - Z ^ 2 = (X - -Z) * (X - Z) := by ring
    refine ⟨?_, e ▸ mul_ne_zero b a⟩
    rw [e, div_add_div _ _ b a]; ring
  obtain ⟨e1, n1⟩ := pair Z₁ h1 h1'
  obtain ⟨e2, n2⟩ := pair Z₂ h2 h2'
  obtain ⟨e3, n3⟩ := pair Z₃ h3 h3'
  calc _ = (1 / (X - -Z₁) + 1 / (X - Z₁)) + (1 / (X - -Z₂) + 1 / (X - Z₂))
        + (1 / (X - -Z₃) + 1 / (X - Z₃)) := by ring
    _ = 0 := by
      rw [e1, e2, e3, div_add_div _ _ n1 n2, div_add_div _ _ (mul_ne_zero n1 n2) n3,
        div_eq_zero_iff]
      left
      linear_combination (2 * X) * (X ^ 2 * hs - hp)

/-- The quartic of the paper. -/
def f (u : ℝ) : ℝ := u ^ 4 - 111 * u ^ 3 + 2777 * u ^ 2 - 7410 * u + 758290

/-- The zeros of the symmetric sextic. -/
def sym (u : ℝ) : Fin 6 → ℝ :=
  ![-(u ^ 2 + 73 + 18 * u + 234), -(u ^ 2 + 73 + 234), -(u ^ 2 + 73),
    u ^ 2 + 73, u ^ 2 + 73 + 234, u ^ 2 + 73 + 18 * u + 234]

/-- The common ratio vector. -/
noncomputable def sigma : Fin 5 → ℝ := ![1 / 3, 20 / 39, 1 / 2, 19 / 39, 2 / 3]

lemma sym_strictMono {u : ℝ} (hu : 0 < u) : StrictMono (sym u) := by
  refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
  have := sq_nonneg u
  fin_cases j <;> simp [sym] <;> linarith

theorem sym_isRatioVector {u : ℝ} (hu : 0 < u) (hf : f u = 0) :
    IsRatioVector (fun _ => 1) (sym u) sigma := by
  have hr := sym_strictMono hu
  have hlt : ∀ j : Fin 5, sym u j.castSucc < sym u j.succ := fun j => hr Fin.castSucc_lt_succ
  have hσ : ∀ j, sigma j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    fin_cases j <;> constructor <;> norm_num [sigma]
  refine fun j => ⟨hσ j, ?_⟩
  have hne := ne_of_gap hr (point_mem (hlt j) (hσ j))
  rw [deriv_p_eq_zero_iff _ _ hne, Fin.sum_univ_six]
  have n0 := hne 0
  have n1 := hne 1
  have n2 := hne 2
  have n3 := hne 3
  have n4 := hne 4
  have n5 := hne 5
  unfold f at hf
  -- the two critical points `X₁ = v + 114`, `X₂ = v + 12 u + 234` with `v = u² + 73`
  have hs : 3 * ((u ^ 2 + 73 + 114) ^ 2 + (u ^ 2 + 73 + 12 * u + 234) ^ 2) =
      2 * ((u ^ 2 + 73) ^ 2 + (u ^ 2 + 73 + 234) ^ 2 + (u ^ 2 + 73 + 18 * u + 234) ^ 2) := by ring
  have hp : 3 * ((u ^ 2 + 73 + 114) ^ 2 * (u ^ 2 + 73 + 12 * u + 234) ^ 2) =
      (u ^ 2 + 73) ^ 2 * (u ^ 2 + 73 + 234) ^ 2 +
        (u ^ 2 + 73) ^ 2 * (u ^ 2 + 73 + 18 * u + 234) ^ 2 +
        (u ^ 2 + 73 + 234) ^ 2 * (u ^ 2 + 73 + 18 * u + 234) ^ 2 := by
    linear_combination (-432 * u) * hf
  generalize hx : sym u j.castSucc + sigma j * (sym u j.succ - sym u j.castSucc) = x at *
  have z0 : sym u 0 = -(u ^ 2 + 73 + 18 * u + 234) := rfl
  have z1 : sym u 1 = -(u ^ 2 + 73 + 234) := rfl
  have z2 : sym u 2 = -(u ^ 2 + 73) := rfl
  have z3 : sym u 3 = u ^ 2 + 73 := rfl
  have z4 : sym u 4 = u ^ 2 + 73 + 234 := rfl
  have z5 : sym u 5 = u ^ 2 + 73 + 18 * u + 234 := rfl
  rw [z0] at n0 ⊢
  rw [z1] at n1 ⊢
  rw [z2] at n2 ⊢
  rw [z3] at n3 ⊢
  rw [z4] at n4 ⊢
  rw [z5] at n5 ⊢
  fin_cases j
  · have e : x = -(u ^ 2 + 73 + 12 * u + 234) := by
      rw [← hx]; simp [sym, sigma]; ring
    refine sum_eq_zero (Y := u ^ 2 + 73 + 114) n3 n2 n4 n1 n5 n0 ?_ ?_
    · rw [e]; linear_combination hs
    · rw [e]; linear_combination hp
  · have e : x = -(u ^ 2 + 73 + 114) := by
      rw [← hx]; simp [sym, sigma]; ring
    refine sum_eq_zero (Y := u ^ 2 + 73 + 12 * u + 234) n3 n2 n4 n1 n5 n0 ?_ ?_
    · rw [e]; linear_combination hs
    · rw [e]; linear_combination hp
  · have e : x = 0 := by
      rw [← hx]; simp [sym, sigma]; ring
    rw [e]; simp only [zero_sub, neg_neg, div_neg]; ring
  · have e : x = u ^ 2 + 73 + 114 := by
      rw [← hx]; simp [sym, sigma]; ring
    refine sum_eq_zero (Y := u ^ 2 + 73 + 12 * u + 234) n3 n2 n4 n1 n5 n0 ?_ ?_
    · rw [e]; linear_combination hs
    · rw [e]; linear_combination hp
  · have e : x = u ^ 2 + 73 + 12 * u + 234 := by
      rw [← hx]; simp [sym, sigma]; ring
    refine sum_eq_zero (Y := u ^ 2 + 73 + 114) n3 n2 n4 n1 n5 n0 ?_ ?_
    · rw [e]; linear_combination hs
    · rw [e]; linear_combination hp

/-! Stage 2: the normalized zeros and the two values of `u`. -/

/-- The zeros with the gaps `1, 13/u, (u² + 73)/(9u), 13/u, 1`, starting at `-1`. -/
noncomputable def zeros (u : ℝ) : Fin 6 → ℝ :=
  ![-1, 0, 13 / u, (u ^ 2 + 190) / (9 * u), (u ^ 2 + 307) / (9 * u), (u ^ 2 + 307) / (9 * u) + 1]

/-- The five gaps of `zeros u`. -/
lemma zeros_gaps {u : ℝ} (hu : 0 < u) :
    (fun j : Fin 5 => zeros u j.succ - zeros u j.castSucc) =
      ![1, 13 / u, (u ^ 2 + 73) / (9 * u), 13 / u, 1] := by
  funext j
  fin_cases j <;> simp [zeros] <;> field_simp <;> ring

lemma zeros_eq {u : ℝ} (hu : 0 < u) (k : Fin 6) :
    zeros u k = 1 / (18 * u) * sym u k + ((u ^ 2 + 307) / (18 * u)) := by
  fin_cases k <;> simp [zeros, sym] <;> field_simp <;> ring

lemma zeros_strictMono {u : ℝ} (hu : 0 < u) : StrictMono (zeros u) := by
  intro i j hij
  have h : 0 < 1 / (18 * u) := by positivity
  rw [zeros_eq hu, zeros_eq hu]
  linarith [mul_lt_mul_of_pos_left (sym_strictMono hu hij) h]

/-- Every positive zero `u` of `f` gives six simple zeros with the ratio vector `sigma`. -/
theorem zeros_isRatioVector {u : ℝ} (hu : 0 < u) (hf : f u = 0) :
    IsRatioVector (fun _ => 1) (zeros u) sigma :=
  (sym_isRatioVector hu hf).affine (sym_strictMono hu) (by positivity) (zeros_eq hu)

lemma f_continuous : Continuous f := by unfold f; fun_prop

/-- `f 45 = 34015` and `f 46 = -33278`. -/
lemma exists_root_45 : ∃ u ∈ Set.Ioo (45 : ℝ) 46, f u = 0 :=
  intermediate_value_Ioo' (by norm_num) f_continuous.continuousOn
    ⟨by norm_num [f], by norm_num [f]⟩

/-- `f 71 = -85403` and `f 72 = 64066`. -/
lemma exists_root_71 : ∃ u ∈ Set.Ioo (71 : ℝ) 72, f u = 0 :=
  intermediate_value_Ioo (by norm_num) f_continuous.continuousOn
    ⟨by norm_num [f], by norm_num [f]⟩

lemma zeros_ne {u u' : ℝ} (hu : 0 < u) (h : u < u') : zeros u ≠ zeros u' := by
  intro e
  have e2 : 13 / u = 13 / u' := congrFun e 2
  exact (div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 13) hu h).ne' e2

/-- The two vectors of zeros, with the values of `u` they come from. -/
theorem exists_pair : ∃ u ∈ Set.Ioo (45 : ℝ) 46, ∃ u' ∈ Set.Ioo (71 : ℝ) 72,
    f u = 0 ∧ f u' = 0 ∧ zeros u ≠ zeros u' ∧
    IsRatioVector (fun _ => 1) (zeros u) sigma ∧ IsRatioVector (fun _ => 1) (zeros u') sigma := by
  obtain ⟨u, hu, hf⟩ := exists_root_45
  obtain ⟨u', hu', hf'⟩ := exists_root_71
  have p : 0 < u := by linarith [hu.1]
  have p' : 0 < u' := by linarith [hu'.1]
  exact ⟨u, hu, u', hu', hf, hf', zeros_ne p (by linarith [hu.2, hu'.1]),
    zeros_isRatioVector p hf, zeros_isRatioVector p' hf'⟩

/-- Main result: two different vectors of six simple zeros, both starting with `-1, 0`, that have
the same ratio vector `(1/3, 20/39, 1/2, 19/39, 2/3)`. -/
theorem ratio_vector_six : ∃ (r r' : Fin 6 → ℝ) (σ : Fin 5 → ℝ),
    StrictMono r ∧ StrictMono r' ∧ r 0 = -1 ∧ r' 0 = -1 ∧ r 1 = 0 ∧ r' 1 = 0 ∧ r ≠ r' ∧
    σ = ![1 / 3, 20 / 39, 1 / 2, 19 / 39, 2 / 3] ∧
    IsRatioVector (fun _ => 1) r σ ∧ IsRatioVector (fun _ => 1) r' σ := by
  obtain ⟨u, hu, u', hu', -, -, hne, h, h'⟩ := exists_pair
  exact ⟨zeros u, zeros u', sigma, zeros_strictMono (by linarith [hu.1]),
    zeros_strictMono (by linarith [hu'.1]), rfl, rfl, rfl, rfl, hne, rfl, h, h'⟩

/-- The printed Conjecture 2.2 is false for `N = 6`. This is the statement of
`RatioFive.conjecture_2_2_five` with six zeros instead of five, negated. -/
theorem not_conjecture_2_2_six :
    ¬ ∀ (m r r' : Fin 6 → ℝ) (σ : Fin 5 → ℝ), (∀ k, 0 < m k) → StrictMono r → StrictMono r' →
      r 0 = -1 → r 1 = 0 → r' 0 = -1 → r' 1 = 0 →
      IsRatioVector m r σ → IsRatioVector m r' σ → r = r' := by
  intro H
  obtain ⟨r, r', σ, hr, hr', h0, h0', h1, h1', hne, -, h, h'⟩ := ratio_vector_six
  exact hne (H _ r r' σ (fun _ => one_pos) hr hr' h0 h1 h0' h1' h h')

/-- The two vectors are not related by any `x ↦ a x + b` either. -/
theorem ratio_vector_six_not_affine : ∃ (r r' : Fin 6 → ℝ) (σ : Fin 5 → ℝ),
    StrictMono r ∧ StrictMono r' ∧
    IsRatioVector (fun _ => 1) r σ ∧ IsRatioVector (fun _ => 1) r' σ ∧
    ¬ ∃ a b : ℝ, ∀ k, r' k = a * r k + b := by
  obtain ⟨r, r', σ, hr, hr', h0, h0', h1, h1', hne, -, h, h'⟩ := ratio_vector_six
  refine ⟨r, r', σ, hr, hr', h, h', fun ⟨a, b, hab⟩ => hne ?_⟩
  have e0 := hab 0
  have e1 := hab 1
  rw [h0, h0'] at e0
  rw [h1, h1'] at e1
  have hb : b = 0 := by linarith
  have ha : a = 1 := by linarith
  funext k
  rw [hab k, ha, hb]; ring

/-! Stage 3: the same for polynomials. -/

open Polynomial in
/-- The monic polynomial with the simple zeros `r k`. -/
noncomputable def poly {N : ℕ} (r : Fin N → ℝ) : ℝ[X] := ∏ k, (X - C (r k))

open Polynomial in
/-- With all exponents 1, the function `p` is the absolute value of the polynomial. -/
lemma p_one_eq_abs {N : ℕ} (r : Fin N → ℝ) (x : ℝ) :
    p (fun _ => 1) r x = |(poly r).eval x| := by
  simp [p, poly, eval_prod, Finset.abs_prod]

open Polynomial in
/-- Off the zeros, `p` with all exponents 1 and the polynomial have the same critical points. -/
lemma derivative_poly_eq_zero_iff {N : ℕ} (r : Fin N → ℝ) {x : ℝ} (hx : ∀ k, x ≠ r k) :
    (derivative (poly r)).eval x = 0 ↔ deriv (p (fun _ => 1) r) x = 0 := by
  have hP : (poly r).eval x ≠ 0 := by
    rw [poly, eval_prod]
    exact prod_ne_zero_iff.2 fun k _ => by simpa using sub_ne_zero.2 (hx k)
  have e : (derivative (poly r)).eval x = (poly r).eval x * ∑ k, 1 / (x - r k) := by
    rw [poly, derivative_prod_finset, eval_finsetSum, eval_prod, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ k)]
    have := sub_ne_zero.2 (hx k)
    simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C]
    field_simp
  rw [deriv_p_eq_zero_iff _ _ hx, e, mul_eq_zero, or_iff_right hP]

open Polynomial in
/-- The polynomial form: two different monic real polynomials of degree 6 with six simple real
zeros `r k` and `r' k`, both starting with `-1, 0`, whose derivatives vanish at the points that
divide the five gaps in the same ratios `1/3, 20/39, 1/2, 19/39, 2/3`. -/
theorem ratio_vector_six_polynomial : ∃ (P P' : ℝ[X]) (r r' : Fin 6 → ℝ) (σ : Fin 5 → ℝ),
    P ≠ P' ∧ P = ∏ k, (X - C (r k)) ∧ P' = ∏ k, (X - C (r' k)) ∧
    StrictMono r ∧ StrictMono r' ∧ r 0 = -1 ∧ r' 0 = -1 ∧ r 1 = 0 ∧ r' 1 = 0 ∧
    σ = ![1 / 3, 20 / 39, 1 / 2, 19 / 39, 2 / 3] ∧
    (∀ j, (derivative P).eval (r j.castSucc + σ j * (r j.succ - r j.castSucc)) = 0) ∧
    (∀ j, (derivative P').eval (r' j.castSucc + σ j * (r' j.succ - r' j.castSucc)) = 0) := by
  obtain ⟨r, r', σ, hr, hr', h0, h0', h1, h1', hne, hσ, h, h'⟩ := ratio_vector_six
  have key : ∀ {s : Fin 6 → ℝ}, StrictMono s → IsRatioVector (fun _ => 1) s σ →
      ∀ j, (derivative (poly s)).eval (s j.castSucc + σ j * (s j.succ - s j.castSucc)) = 0 :=
    fun hs H j => (derivative_poly_eq_zero_iff _
      (ne_of_gap hs (point_mem (hs Fin.castSucc_lt_succ) (H j).1))).2 (H j).2
  have rng : ∀ s : Fin 6 → ℝ, Set.range s = {x | (poly s).eval x = 0} := by
    intro s
    ext x
    have e : (poly s).eval x = ∏ k, (x - s k) := by simp [poly, eval_prod]
    change (∃ k, s k = x) ↔ (poly s).eval x = 0
    rw [e, prod_eq_zero_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, mem_univ k, sub_eq_zero.2 hk.symm⟩,
      fun ⟨k, _, hk⟩ => ⟨k, (sub_eq_zero.1 hk).symm⟩⟩
  refine ⟨poly r, poly r', r, r', σ, fun e => hne ?_, rfl, rfl, hr, hr', h0, h0', h1, h1', hσ,
    key hr h, key hr' h'⟩
  exact (StrictMono.range_inj hr hr').1 (by rw [rng, rng, e])

end RatioSix

#print axioms RatioSix.zeros_isRatioVector
#print axioms RatioSix.exists_pair
#print axioms RatioSix.ratio_vector_six
#print axioms RatioSix.not_conjecture_2_2_six
#print axioms RatioSix.ratio_vector_six_not_affine
#print axioms RatioSix.ratio_vector_six_polynomial
