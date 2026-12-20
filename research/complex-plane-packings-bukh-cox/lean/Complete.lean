import Defs

namespace Plane
open Complex
open scoped ComplexConjugate

theorem upper (B : V5 → V5 → ℂ) (Z : Fin 4 → V5) (a : Fin 3) (s : ℝ)
    (symm : ∀ u v, conj (B u v) = B v u)
    (hu : ∀ j k, j ≤ k → j ≠ 3 → k ≠ 3 → B (Z j) (Z k) = h a s j k)
    (β : ℂ)
    (hr : ∀ j, B (Z j) (Z 1) + B (Z j) (Z 2) + B (Z j) (Z 3) = β * B (Z j) (Z 0))
    (ht : ∀ j, (h a s j 1 : ℂ) + h a s j 2 + h a s j 3 = β * h a s j 0) :
    BlockOK B a s Z := by
  have flip (j k : Fin 4) (he : B (Z j) (Z k) = h a s j k) :
      B (Z k) (Z j) = h a s k j := by
    rw [← symm, he, Complex.conj_ofReal]
    unfold h
    simp only [and_comm, or_comm, eq_comm]
  have last (j : Fin 4) (h0 : B (Z j) (Z 0) = h a s j 0)
      (h1 : B (Z j) (Z 1) = h a s j 1) (h2 : B (Z j) (Z 2) = h a s j 2) :
      B (Z j) (Z 3) = h a s j 3 := by
    have e := hr j
    rw [h0,h1,h2, ← ht j] at e
    exact add_left_cancel e
  have core (j k : Fin 4) (hj : j ≠ 3) (hk : k ≠ 3) :
      B (Z j) (Z k) = h a s j k := by
    rcases le_total j k with h'|h'
    · exact hu j k h' hj hk
    · exact flip k j (hu k j h' hk hj)
  have first (j : Fin 4) (hj : j ≠ 3) (k : Fin 4) : B (Z j) (Z k) = h a s j k := by
    by_cases hk : k = 3
    · subst k
      exact last j (core j 0 hj (by decide)) (core j 1 hj (by decide)) (core j 2 hj (by decide))
    exact core j k hj hk
  intro j k
  by_cases hj : j = 3
  · subst j
    by_cases hk : k = 3
    · subst k
      exact last 3 (flip 0 3 (first 0 (by decide) 3)) (flip 1 3 (first 1 (by decide) 3))
        (flip 2 3 (first 2 (by decide) 3))
    exact flip k 3 (first k hk 3)
  exact first j hj k

theorem target0 {s : ℝ} (hs : s^2 = 3) (j : Fin 4) :
    (h 0 s j 1 : ℂ) + h 0 s j 2 + h 0 s j 3 = s * (h 0 s j 0 : ℂ) := by
  have hs' : (s:ℂ)^2 = 3 := by exact_mod_cast hs
  fin_cases j <;> simp +decide [h,c,t]
  · linear_combination hs'/2
  all_goals linear_combination -hs'/2

theorem target2 (s : ℝ) (j : Fin 4) :
    (h 2 s j 1 : ℂ) + h 2 s j 2 + h 2 s j 3 = 0 * (h 2 s j 0 : ℂ) := by
  fin_cases j <;> simp +decide [h,Matrix.cons_val] <;> ring

theorem sym0 (u v : V5) : conj (B0 u v) = B0 v u := by simp [B0]; ring
theorem sym1 (u v : V5) : conj (B1 u v) = B1 v u := by simp [B1]; ring
theorem sym2 (u v : V5) : conj (B2 u v) = B2 v u := by simp [B2]; ring

theorem complete1 (Z : Fin 4 → V5) (s : ℝ)
    (hu : ∀ j k, j ≤ k → B1 (Z j) (Z k) = h 1 s j k) : BlockOK B1 1 s Z := by
  intro j k
  rcases le_total j k with hj|hj
  · exact hu j k hj
  rw [← sym1, hu k j hj, Complex.conj_ofReal]
  unfold h
  simp only [and_comm, or_comm, eq_comm]

end Plane
