import Mathlib

namespace A007293Salvage

open scoped BigOperators

/-- Counting the occurrences proves that the set of admissible words is bounded in length. -/
theorem valid_word_length {n : ℕ} (w : List (Fin n))
    (h : ∀ a : Fin n, w.count a = 2) : w.length = 2 * n := by
  have hu : w.toFinset = Finset.univ := by
    ext a
    simp only [Finset.mem_univ, iff_true, List.mem_toFinset]
    exact List.count_pos_iff.mp (by rw [h]; decide)
  have hs := List.sum_toFinset_count_eq_length w
  rw [hu] at hs
  simpa [h, Nat.mul_comm] using hs.symm

/-- The coefficient constraint uniquely fixes every positive primitive count. -/
theorem primitive_counts_unique (r : PowerSeries ℚ) (p q : ℕ → ℕ)
    (hp : ∀ m, 1 ≤ m → (p m : ℚ) = 1 + PowerSeries.coeff m r)
    (hq : ∀ m, 1 ≤ m → (q m : ℚ) = 1 + PowerSeries.coeff m r)
    {m : ℕ} (hm : 1 ≤ m) : p m = q m := by
  exact_mod_cast (hp m hm).trans (hq m hm).symm

/-- The Euler coefficient uses only primitive counts in degrees 2 through n. -/
theorem euler_coefficient_congr (p q : ℕ → ℕ) (n : ℕ)
    (h : ∀ m, 2 ≤ m → m ≤ n → p m = q m) :
    PowerSeries.coeff n
      (∏ m ∈ Finset.Icc 2 n,
        ((1 : PowerSeries ℚ) - PowerSeries.X ^ m)⁻¹ ^ p m) =
    PowerSeries.coeff n
      (∏ m ∈ Finset.Icc 2 n,
        ((1 : PowerSeries ℚ) - PowerSeries.X ^ m)⁻¹ ^ q m) := by
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  rw [h m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2]

end A007293Salvage
