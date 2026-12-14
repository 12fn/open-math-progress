import Mathlib

namespace FourPositiveCubes

def IsTerm (k : ℕ) : Prop :=
  ∃ w x y z : ℕ, 0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    k ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 + z ^ 3

noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem enumeration_implies_all_terms
    (h : ∀ n : ℕ, 50 < n → a n = n + 21) :
    ∀ k : ℕ, 72 ≤ k → IsTerm k := by
  intro k hk
  have he : Nat.nth IsTerm (k - 21 - 1) = k := by
    have := h (k - 21) (by omega)
    simpa only [a, Nat.sub_add_cancel (by omega : 21 ≤ k)] using this
  have hm := Nat.nth_mem_of_ne_zero (p := IsTerm) (n := k - 21 - 1) (by omega)
  rwa [he] at hm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a274334.R1.lean#L34-L37 (via LTS Wiki)
theorem isTerm_mul {d : ℕ} (h : IsTerm d) {m : ℕ} (hm : 0 < m) : IsTerm (d * m) := by
  obtain ⟨w, x, y, z, hw, hx, hy, hz, e⟩ := h
  exact ⟨w * m, x * m, y * m, z * m, Nat.mul_pos hw hm, Nat.mul_pos hx hm,
    Nat.mul_pos hy hm, Nat.mul_pos hz hm, by rw [mul_pow, e]; ring⟩

theorem seven : IsTerm 7 := by
  exact ⟨1, 1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

open scoped BigOperators

theorem affine_rigidity {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (m r : ℝ)
    (hu : ∀ i, 0 < u i)
    (h0 : ∑ i, u i ^ 3 = m ^ 3)
    (h1 : ∑ i, u i ^ 2 * v i = m ^ 2 * r)
    (h2 : ∑ i, u i * v i ^ 2 = m * r ^ 2) :
    ∀ i, m * v i = r * u i := by
  have hz : ∑ i, u i * (m * v i - r * u i) ^ 2 = 0 := by
    calc
      _ = m ^ 2 * (∑ i, u i * v i ^ 2) -
          2 * m * r * (∑ i, u i ^ 2 * v i) + r ^ 2 * (∑ i, u i ^ 3) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [h0, h1, h2]; ring
  have hn : ∀ i ∈ Finset.univ, 0 ≤ u i * (m * v i - r * u i) ^ 2 := by
    intro i _
    exact mul_nonneg (le_of_lt (hu i)) (sq_nonneg _)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
  have hs : (m * v i - r * u i) ^ 2 = 0 :=
    (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hu i))
  nlinarith [sq_nonneg (m * v i - r * u i)]

theorem quadratic_identity (u v : ℤ) :
    (u ^ 2 + 12*u*v + 6*v^2)^3 =
      (u ^ 2 - 12*u*v + 6*v^2)^3 +
      (u ^ 2 + 12*u*v - 6*v^2)^3 +
      (-u ^ 2 + 12*u*v + 6*v^2)^3 + (12*u*v)^3 := by ring

end FourPositiveCubes
