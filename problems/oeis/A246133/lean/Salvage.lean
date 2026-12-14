import Mathlib

/-! Salvage for OEIS A246133: the target implies the converse of Wolstenholme's theorem
(if `binomial (2n-1) (n-1) ≡ 1 (mod n^3)` and `n > 1` then `n` is prime). The definition of `a`
is copied verbatim from the statement file so that this file checks on its own. -/

namespace OMA.S_oeis_a246133
def a (n : ℕ) : ℕ := (Nat.centralBinom n - 2) % n ^ 3
end OMA.S_oeis_a246133

namespace WolstenholmeConverse
open OMA.S_oeis_a246133

theorem centralBinom_succ_eq (m : ℕ) :
    Nat.centralBinom (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
  have h1 : Nat.centralBinom (m + 1) = Nat.choose (2 * m + 1 + 1) (m + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
  have h2 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    rw [← Nat.choose_symm (by omega)]; congr 1; omega
  rw [h1, Nat.choose_succ_succ, h2]; ring

/-- The target statement implies the converse of Wolstenholme's theorem. -/
theorem converse_of_main
    (main : ∀ n : ℕ, 3 < n → (a n = 0 ↔ n.Prime))
    (n : ℕ) (hn : 1 < n) (h : Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 3]) : n.Prime := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel] at h
  by_cases h3 : 3 < m + 1
  · refine (main _ h3).mp ?_
    have hpos : 1 ≤ Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
    have hd : (m + 1) ^ 3 ∣ Nat.choose (2 * m + 1) m - 1 :=
      (Nat.modEq_iff_dvd' hpos).mp h.symm
    unfold a
    rw [centralBinom_succ_eq]
    apply Nat.mod_eq_zero_of_dvd
    rw [show 2 * Nat.choose (2 * m + 1) m - 2 = 2 * (Nat.choose (2 * m + 1) m - 1) by omega]
    exact Dvd.dvd.mul_left hd 2
  · have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three

end WolstenholmeConverse
