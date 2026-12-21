import Mathlib

/-! Numerical consequences of hyperplane restriction and the exact Koszul sequence.
The geometric hypotheses appearing here are proved on paper. -/
namespace Physical

/-- E i j represents the Euler characteristic of O(-i,-j). -/
def koszul (E : ℕ → ℕ → ℤ) (h k l d : ℕ) : ℤ :=
  E 0 0 - E h k - E l d + E (h+l) (k+d)

theorem product_intersection (E : ℕ → ℕ → ℤ) (D p q : ℤ)
    (hA : ∀ i j, E (i+1) j = E i j - D*(q - D*j))
    (hB : ∀ j, E 0 (j+1) = E 0 j - D*p) (h k l d : ℕ) :
    koszul E h k l d = D^2 * ((h : ℤ)*d + (k : ℤ)*l) := by
  have edge (j : ℕ) : E 0 j = E 0 0 - D*p*j := by
    induction j with
    | zero => simp
    | succ j ih => rw [hB, ih, Nat.cast_succ]; ring
  have grid (i j : ℕ) : E i j = E 0 0 - D*p*j - D*(q - D*j)*i := by
    induction i with
    | zero => simp [edge j]
    | succ i ih => rw [hA, ih, Nat.cast_succ]; ring
  unfold koszul
  rw [grid h, grid l, grid (h+l)]
  push_cast
  ring

/-- The denominator-free form also covers n = 1. The two 3's account
for the two types of intersections at infinity. -/
theorem degree_from_intersections (n : ℕ) (hn : n ≠ 0) (N : ℤ)
    (E : ℕ → ℕ → ℤ) (p q : ℤ)
    (hA : ∀ i j, E (i+1) j = E i j - 2^(n-1)*(q - 2^(n-1)*j))
    (hB : ∀ j, E 0 (j+1) = E 0 j - 2^(n-1)*p)
    (decomp : koszul E (n+2) (3*n) (3*n) (n+2) =
        2^n*N + (2^(n-1))^2 * ((n : ℤ)*(n-1)*1 + n*3 + n*3)) :
    4*N = 2^n * (9*(n : ℤ)^2 - n + 4) := by
  rw [product_intersection E (2^(n-1)) p q hA hB] at decomp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [pow_succ] at decomp ⊢
  push_cast at decomp ⊢
  apply mul_left_cancel₀ (show (2 : ℤ)^k ≠ 0 by positivity)
  linear_combination -2 * decomp

/-- Counts in the three families from the small-mass limit. -/
theorem path_count (n : ℕ) (hn : n ≠ 0) :
    4 * ((2 : ℤ)^n + n * 4 * 2^(n-1) + (n : ℤ)*(n-1)*9*2^(n-2)) =
      2^n * (9*(n : ℤ)^2 - n + 4) := by
  match n with
  | 0 => contradiction
  | 1 => norm_num
  | k+2 =>
    simp only [Nat.add_sub_cancel, Nat.succ_sub_one, pow_succ]
    push_cast
    ring

#print axioms degree_from_intersections
#print axioms path_count
end Physical
