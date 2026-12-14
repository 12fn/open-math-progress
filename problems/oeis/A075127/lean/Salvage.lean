import Mathlib

namespace A075127Salvage

-- The definitions below reproduce the predicates and enumeration in the statement.
def IsPerfectPower (n : ℕ) : Prop := ∃ m k : ℕ, 1 ≤ m ∧ 2 ≤ k ∧ m ^ k = n

def IsSafePerfectPower (n : ℕ) : Prop :=
  IsPerfectPower n ∧ Odd n ∧ IsPerfectPower ((n - 1) / 2)

noncomputable def a (n : ℕ) : ℕ := Nat.nth IsSafePerfectPower (n - 1)

theorem safe_of_equation {x y m n : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (h : x ^ m = 2 * y ^ n + 1) :
    IsSafePerfectPower (x ^ m) := by
  refine ⟨⟨x, m, hx, hm, rfl⟩, ?_, ?_⟩
  · exact ⟨y ^ n, by omega⟩
  · refine ⟨y, n, hy, hn, ?_⟩
    rw [h]
    omega

theorem safe_243 : IsSafePerfectPower 243 := by
  exact ⟨⟨3, 5, by norm_num, by norm_num, by norm_num⟩,
    ⟨121, by norm_num⟩, ⟨11, 2, by norm_num, by norm_num, by norm_num⟩⟩

theorem safe_occurs {N : ℕ} (h : IsSafePerfectPower N) :
    ∃ k : ℕ, a (k + 1) = N := by
  classical
  exact ⟨Nat.count IsSafePerfectPower N, by simpa [a] using Nat.nth_count h⟩

def pell : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => (3 * (pell n).1 + 4 * (pell n).2,
      2 * (pell n).1 + 3 * (pell n).2)

theorem pell_identity (n : ℕ) : (pell n).1 ^ 2 = 2 * (pell n).2 ^ 2 + 1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; nlinarith

theorem pell_positive (n : ℕ) : 1 ≤ (pell n).1 ∧ 1 ≤ (pell (n+1)).2 := by
  have h : 1 ≤ (pell n).1 := by
    have := pell_identity n
    nlinarith
  exact ⟨h, by simpa only [pell] using (show 1 ≤ 2 * (pell n).1 + 3 * (pell n).2 by omega)⟩

theorem pell_safe (n : ℕ) : IsSafePerfectPower ((pell (n+1)).1 ^ 2) :=
  safe_of_equation (pell_positive (n+1)).1 (pell_positive n).2
    (by omega) (by omega) (pell_identity (n+1))

theorem pell_square_recurrence (n : ℕ) :
    ((pell (n+3)).1 ^ 2 : ℤ) =
      35 * (pell (n+2)).1 ^ 2 - 35 * (pell (n+1)).1 ^ 2 + (pell n).1 ^ 2 := by
  simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

end A075127Salvage
