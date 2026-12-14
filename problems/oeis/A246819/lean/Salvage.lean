import Mathlib

/-! Salvage for OEIS A246819. The definitions are copied verbatim from the statement file so that
this file checks on its own. Easy half: every admissible `k` is at least `prime(n)^2 + 1`, because
`k - 1` must be composite with least prime factor at least `prime(n)`. -/

namespace OMA.S_oeis_a246819
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)
noncomputable def A242719 (n : ℕ) : ℕ :=
  sInf {k : ℕ | Even k ∧ Nat.minFac (k - 3) > Nat.minFac (k - 1) ∧ Nat.minFac (k - 1) ≥ p n}
end OMA.S_oeis_a246819

namespace RoughPairs
open OMA.S_oeis_a246819

theorem two_le_p (n : ℕ) : 2 ≤ p n := (Nat.prime_nth_prime _).two_le

/-- In an admissible `k`, the number `k - 1` is composite and at least `prime(n)^2`. -/
theorem admissible_lower (n k : ℕ)
    (h1 : Nat.minFac (k - 3) > Nat.minFac (k - 1)) (h2 : Nat.minFac (k - 1) ≥ p n) :
    ¬ (k - 1).Prime ∧ p n ^ 2 + 1 ≤ k := by
  have hp := two_le_p n
  have hk0 : k - 1 ≠ 0 := by
    intro h0
    have h3 : k - 3 = 0 := by omega
    rw [h0, h3] at h1
    exact lt_irrefl _ h1
  have hk1 : k - 1 ≠ 1 := by
    intro h
    rw [h, Nat.minFac_one] at h2
    omega
  have hnp : ¬ (k - 1).Prime := by
    intro hpr
    rw [hpr.minFac_eq] at h1
    have h3 : 2 ≤ k - 3 ∨ k - 3 = 1 ∨ k - 3 = 0 := by omega
    rcases h3 with h3 | h3 | h3
    · have := Nat.minFac_le (show 0 < k - 3 by omega)
      omega
    · rw [h3, Nat.minFac_one] at h1; omega
    · rw [h3, Nat.minFac_zero] at h1; omega
  refine ⟨hnp, ?_⟩
  have hsq := Nat.minFac_sq_le_self (show 0 < k - 1 by omega) hnp
  have : p n ^ 2 ≤ Nat.minFac (k - 1) ^ 2 := Nat.pow_le_pow_left h2 2
  omega

/-- If an admissible `k` exists, then `A242719 n ≥ prime(n)^2 + 1`. -/
theorem A242719_lower (n : ℕ)
    (hne : {k : ℕ | Even k ∧ Nat.minFac (k - 3) > Nat.minFac (k - 1) ∧
      Nat.minFac (k - 1) ≥ p n}.Nonempty) : p n ^ 2 + 1 ≤ A242719 n := by
  obtain ⟨-, h1, h2⟩ := Nat.sInf_mem hne
  exact (admissible_lower n _ h1 h2).2

end RoughPairs
