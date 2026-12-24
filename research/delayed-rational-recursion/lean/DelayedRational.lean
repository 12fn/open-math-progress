import Mathlib
open Polynomial
namespace DelayedRational

/-- `x (j + m)` is the current value and `x j` the value `m` steps earlier:
the recursion x_(n+1) = 1 + p x_(n-m) / x_n^2, started at any time. -/
def Solves (p : ℝ) (m : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ j, x (j + m + 1) = 1 + p * x j / x (j + m) ^ 2

/-- characteristic polynomial of the linearization at the equilibrium, with b = p / L^2 -/
noncomputable def P (m : ℕ) (b : ℝ) (z : ℂ) : ℂ := z ^ (m + 1) + 2 * b * z ^ m - b

/-- **Odd delay, equilibrium:** for b > 1/3 the polynomial has a real root below -1. -/
theorem odd_root {m : ℕ} (hm : Odd m) {b : ℝ} (hb : 1 / 3 < b) :
    ∃ z : ℝ, z < -1 ∧ P m b z = 0 := by
  let f : ℝ → ℝ := fun z => z ^ (m + 1) + 2 * b * z ^ m - b
  have hc : Continuous f := by fun_prop
  have h1 : f (-1) < 0 := by
    simp only [f, hm.neg_one_pow, hm.add_one.neg_one_pow]; linarith
  have h2 : 0 ≤ f (-(1 + 2 * b)) := by
    have e : f (-(1 + 2 * b)) = (1 + 2 * b) ^ m - b := by
      simp only [f, pow_succ, hm.neg_pow]; ring
    rw [e]
    have : 1 + 2 * b ≤ (1 + 2 * b) ^ m := le_self_pow₀ (by linarith) hm.pos.ne'
    linarith
  obtain ⟨z, ⟨_, hz2⟩, hz⟩ := intermediate_value_Icc' (by linarith : -(1 + 2 * b) ≤ -1)
    hc.continuousOn ⟨h1.le, h2⟩
  refine ⟨z, lt_of_le_of_ne hz2 (fun h => ?_), ?_⟩
  · rw [h] at hz; linarith
  · have h3 : z ^ (m + 1) + 2 * b * z ^ m - b = 0 := hz
    rw [P]; exact_mod_cast h3

/-- the two values of the 2-cycle -/
noncomputable def U (p : ℝ) : ℝ := p * (1 + √(4 * p - 3)) / (2 * (1 - p))
noncomputable def V (p : ℝ) : ℝ := p * (1 - √(4 * p - 3)) / (2 * (1 - p))

lemma sum_prod {p : ℝ} (h1 : 3 / 4 < p) (h2 : p < 1) :
    U p + V p = p / (1 - p) ∧ U p * V p = p ^ 2 / (1 - p) := by
  have hs : √(4 * p - 3) ^ 2 = 4 * p - 3 := Real.sq_sqrt (by linarith)
  have : 1 - p ≠ 0 := by linarith
  constructor
  · rw [U, V]; field_simp; ring
  · rw [U, V]
    generalize √(4 * p - 3) = s at hs
    field_simp
    linear_combination (-1) * hs

lemma pos {p : ℝ} (h1 : 3 / 4 < p) (h2 : p < 1) : 0 < V p ∧ V p < U p := by
  have hs : √(4 * p - 3) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hs0 : 0 < √(4 * p - 3) := Real.sqrt_pos.2 (by linarith)
  constructor
  · exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · rw [U, V, div_lt_div_iff_of_pos_right (by linarith)]
    nlinarith

/-- **Exactly one 2-cycle:** the two equations of an alternating solution have, for 3/4 < p < 1,
one pair of different positive solutions, up to the order. -/
theorem two_cycle {p : ℝ} (h1 : 3 / 4 < p) (h2 : p < 1) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) : (u = 1 + p * u / v ^ 2 ∧ v = 1 + p * v / u ^ 2) ↔
      (u = U p ∧ v = V p) ∨ (u = V p ∧ v = U p) := by
  obtain ⟨hs, hq⟩ := sum_prod h1 h2
  have hp : 1 - p ≠ 0 := by linarith
  have key : (u = 1 + p * u / v ^ 2 ∧ v = 1 + p * v / u ^ 2) ↔
      (u * v ^ 2 = v ^ 2 + p * u ∧ v * u ^ 2 = u ^ 2 + p * v) := by
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> field_simp at a b ⊢ <;> linarith
  rw [key]
  constructor
  · rintro ⟨a, b⟩
    have c : u * v + p = u + v := by
      have : (v - u) * (u * v + p - (u + v)) = 0 := by linear_combination a - b
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : u = v) huv
      · linarith
    have d : u * v * (1 - p) = p ^ 2 := by
      have h3 : (u * v) * (u * v * (1 - p) - p ^ 2) = 0 := by
        have h4 : (u * v ^ 2 - v ^ 2) * (v * u ^ 2 - u ^ 2) = p * u * (p * v) := by
          rw [a, b]; ring
        have h5 : (u - 1) * (v - 1) = 1 - p := by linarith
        linear_combination h4 - (u * v) ^ 2 * h5
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (by positivity)
      · linarith
    have e1 : u * v = U p * V p := by rw [hq]; field_simp; linarith
    have e2 : u + v = U p + V p := by
      rw [hs]; field_simp; linear_combination (1 - p) * (-c) + d
    have e3 : (u - U p) * (u - V p) = 0 := by linear_combination u * e2 - e1
    rcases mul_eq_zero.1 e3 with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · have a : U p * V p = p * (U p + V p) := by rw [hs, hq]; ring
    have b : U p * V p + p = U p + V p := by rw [hs, hq]; field_simp; ring
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by linear_combination V p * b + a, by linear_combination U p * b + a⟩
    · exact ⟨by linear_combination U p * b + a, by linear_combination V p * b + a⟩

/-- For an odd delay the alternating sequence u, v, u, v, ... solves the recursion exactly if u and v
solve the two equations. -/
theorem alternating {m : ℕ} (hm : Odd m) (p u v : ℝ) :
    Solves p m (fun n => if Even n then u else v) ↔
      (u = 1 + p * u / v ^ 2 ∧ v = 1 + p * v / u ^ 2) := by
  have h : ∀ j : ℕ, (Even (j + m) ↔ ¬ Even j) ∧ (Even (j + m + 1) ↔ Even j) := by
    intro j
    have : ¬ Even m := Nat.not_even_iff_odd.2 hm
    constructor <;> simp only [Nat.even_add, Nat.not_even_one, this] <;> tauto
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    rw [Solves] at hx
    simp only [(h 0).1, (h 0).2, (h 1).1, (h 1).2, Nat.not_even_one, not_false_eq_true,
      Even.zero, not_true_eq_false, if_true, if_false] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨a, b⟩ j
    simp only [(h j).1, (h j).2]
    by_cases hj : Even j
    · simpa [hj] using a
    · simpa [hj] using b

/-- **Odd delay, the 2-cycle attracts:** the equation for the inverse multipliers w of the cycle
(h = (m+1)/2) has no solution with |w| ≤ 1. -/
theorem multipliers {p : ℝ} (h1 : 3 / 4 < p) (h2 : p < 1) (h : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 - ((p / V p ^ 2 : ℝ) : ℂ) * w ^ h) * (1 - ((p / U p ^ 2 : ℝ) : ℂ) * w ^ h) ≠
      ((2 * p * U p / V p ^ 3 * (2 * p * V p / U p ^ 3) : ℝ) : ℂ) * w := by
  obtain ⟨hv, hlt⟩ := pos h1 h2
  have hu := hv.trans hlt
  obtain ⟨a, b⟩ := (two_cycle h1 h2 hu hv hlt.ne').2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨-, hq⟩ := sum_prod h1 h2
  set u := U p
  set v := V p
  have hp : 0 < p := by linarith
  have c1 : 1 - p / v ^ 2 = 1 / u := by field_simp at a ⊢; linarith
  have c2 : 1 - p / u ^ 2 = 1 / v := by field_simp at b ⊢; linarith
  have low : ∀ c : ℝ, 0 ≤ c → 1 - c ≤ ‖1 - (c : ℂ) * w ^ h‖ := by
    intro c hc
    have h3 := norm_sub_norm_le (1 : ℂ) ((c : ℂ) * w ^ h)
    have h4 : ‖(c : ℂ) * w ^ h‖ ≤ c := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, norm_pow]
      exact mul_le_of_le_one_right hc (pow_le_one₀ (norm_nonneg _) hw)
    rw [norm_one] at h3
    linarith
  intro he
  have e1 := congrArg norm he
  rw [norm_mul, norm_mul, Complex.norm_real] at e1
  have l1 := low (p / v ^ 2) (by positivity)
  have l2 := low (p / u ^ 2) (by positivity)
  rw [c1] at l1
  rw [c2] at l2
  have l3 := mul_le_mul l1 l2 (by positivity) (norm_nonneg _)
  have r1 : 2 * p * u / v ^ 3 * (2 * p * v / u ^ 3) = 4 * p ^ 2 / (u * v) ^ 2 := by
    field_simp; ring
  rw [e1, r1, Real.norm_of_nonneg (by positivity)] at l3
  have r2 : 1 / u * (1 / v) = u * v / (u * v) ^ 2 := by field_simp
  have r3 : 4 * p ^ 2 / (u * v) ^ 2 * ‖w‖ ≤ 4 * p ^ 2 / (u * v) ^ 2 :=
    mul_le_of_le_one_right (by positivity) hw
  have r4 := (r2 ▸ l3).trans r3
  rw [div_le_div_iff_of_pos_right (by positivity), hq, div_le_iff₀ (by linarith)] at r4
  nlinarith [pow_pos hp 2]

/-- a polynomial of degree n has a root within n |f(a)/f'(a)| of a -/
lemma root_near (f : ℂ[X]) {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : f.natDegree * ‖f.eval a‖ < ρ * ‖f.derivative.eval a‖) :
    ∃ z, f.eval z = 0 ∧ ‖a - z‖ < ρ := by
  by_contra hno
  push Not at hno
  have hf : f ≠ 0 := by rintro rfl; simp at h
  have ha : f.eval a ≠ 0 := fun ha => by have := hno a ha; simp at this; linarith
  have h1 := (IsAlgClosed.splits f).eval_derivative_div_eval_of_ne_zero ha
  have h2 : ‖(f.roots.map fun z => 1 / (a - z)).sum‖ ≤ f.natDegree * (1 / ρ) := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ (1 / ρ) ?_).trans ?_
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      have := hno z ((mem_roots hf).1 hz)
      simp only [Function.comp, norm_div, norm_one]
      exact one_div_le_one_div_of_le hρ this
    · rw [Multiset.card_map, nsmul_eq_mul, (IsAlgClosed.splits f).natDegree_eq_card_roots]
  rw [← h1, norm_div, div_le_iff₀ (norm_pos_iff.2 ha)] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hρ.le
  have h4 : ρ * (f.natDegree * (1 / ρ) * ‖f.eval a‖) = f.natDegree * ‖f.eval a‖ := by field_simp
  linarith

/-- **Even delay m = 6, p = 1155/1156:** L = 55/34 is the equilibrium, b = 21/55, and the
characteristic polynomial has a root outside the unit circle. -/
theorem six : ∃ L b : ℝ, 0 < L ∧ L = 1 + (1155 / 1156) * L / L ^ 2 ∧ b = (1155 / 1156) / L ^ 2 ∧
    ∃ z : ℂ, 1 < ‖z‖ ∧ P 6 b z = 0 := by
  refine ⟨55 / 34, 21 / 55, by norm_num, by norm_num, by norm_num, ?_⟩
  set f : ℂ[X] := C 55 * X ^ 7 + C 42 * X ^ 6 - C 21 with hf
  have hd : f.natDegree = 7 := by rw [hf]; compute_degree!
  set a : ℂ := ⟨-9421013 / 10000000, 3365131 / 10000000⟩ with ha
  have e1 : f.eval a = 55 * a ^ 7 + 42 * a ^ 6 - 21 := by simp [hf]
  have e2 : f.derivative.eval a = 385 * a ^ 6 + 252 * a ^ 5 := by
    simp [hf]; ring
  have n1 : ‖f.eval a‖ ≤ 1 / 10000 := by
    rw [e1]
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [ha, pow_succ, Complex.mul_re, Complex.mul_im]
  have n2 : 100 ≤ ‖f.derivative.eval a‖ := by
    rw [e2]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [ha, pow_succ, Complex.mul_re, Complex.mul_im]
  obtain ⟨z, hz, hz2⟩ := root_near f (a := a) (ρ := 1 / 10000) (by norm_num) (by
    rw [hd]; push_cast; nlinarith)
  refine ⟨z, ?_, ?_⟩
  · have n3 : 1 + 1 / 10000 ≤ ‖a‖ := by
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num [ha]
    have := norm_sub_norm_le a z
    linarith
  · simp only [hf, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hz
    rw [P]
    push_cast
    linear_combination hz / 55

end DelayedRational

#print axioms DelayedRational.odd_root
#print axioms DelayedRational.two_cycle
#print axioms DelayedRational.alternating
#print axioms DelayedRational.multipliers
#print axioms DelayedRational.root_near
#print axioms DelayedRational.six
