import Mathlib

namespace A280153

def Target : Prop :=
  ∀ n : ℕ, 1 < n → ∃ x y z k : ℕ, 0 < x ∧ n = x ^ 3 + 2 * y ^ 3 + z ^ 2 + 4 ^ k

theorem powFour (k : ℕ) : (4 : ℕ) ^ k = (2 ^ k) ^ 2 := by
  calc
    (4 : ℕ) ^ k = (2 ^ 2) ^ k := by rfl
    _ = 2 ^ (2 * k) := (pow_mul _ _ _).symm
    _ = 2 ^ (k * 2) := by rw [Nat.mul_comm 2 k]
    _ = (2 ^ k) ^ 2 := pow_mul _ _ _

theorem sunA262857_case_1211 (h : Target) :
    ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 3 + 2 * x ^ 3 + y ^ 2 + z ^ 2 := by
  intro n
  match n with
  | 0 => exact ⟨0, 0, 0, 0, rfl⟩
  | 1 => exact ⟨0, 0, 0, 1, rfl⟩
  | m + 2 =>
    obtain ⟨w, x, y, k, _, heq⟩ := h (m + 2) (by omega)
    exact ⟨w, x, y, 2 ^ k, heq.trans (congrArg (_ + ·) (powFour k))⟩

theorem sunConjecture6_2_ii_base4 (h : Target) :
    ∀ n : ℕ, 0 < n → ∃ x y z k : ℕ, n = x ^ 3 + 2 * y ^ 3 + z ^ 2 + 4 ^ k := by
  intro n hn
  by_cases h1 : n = 1
  · subst n
    exact ⟨0, 0, 0, 0, rfl⟩
  obtain ⟨x, y, z, k, _, heq⟩ := h n (by omega)
  exact ⟨x, y, z, k, heq⟩

end A280153
