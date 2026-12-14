import Mathlib

/-! Salvage for OEIS A246821. The definitions are copied verbatim from the statement file so that
this file checks on its own. Easy half: every admissible `k` is at least `prime(n)^2 + 3`, because
`k - 3` must be composite with least prime factor at least `prime(n)`. -/

namespace OMA.S_oeis_a246821
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)
noncomputable def A242720 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 4 ≤ k ∧ Even k ∧ ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧
    Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ pr n ≤ Nat.minFac (k - 3)}
end OMA.S_oeis_a246821

namespace RoughPairsUp
open OMA.S_oeis_a246821

theorem two_le_pr (n : ℕ) : 2 ≤ pr n := (Nat.prime_nth_prime _).two_le

/-- In an admissible `k`, the number `k - 3` is composite and at least `prime(n)^2`. -/
theorem admissible_lower (n k : ℕ) (h4 : 4 ≤ k)
    (ht : ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)))
    (h1 : Nat.minFac (k - 3) < Nat.minFac (k - 1)) (h2 : pr n ≤ Nat.minFac (k - 3)) :
    ¬ (k - 3).Prime ∧ pr n ^ 2 + 3 ≤ k := by
  have hp := two_le_pr n
  have hk1 : k - 3 ≠ 1 := by
    intro h
    rw [h, Nat.minFac_one] at h2
    omega
  have hnp : ¬ (k - 3).Prime := by
    intro hpr
    rw [hpr.minFac_eq] at h1
    have hle := Nat.minFac_le (show 0 < k - 1 by omega)
    have hdvd := Nat.minFac_dvd (k - 1)
    have hcase : Nat.minFac (k - 1) = k - 2 ∨ Nat.minFac (k - 1) = k - 1 := by omega
    rcases hcase with hc | hc
    · rw [hc] at hdvd
      have h' : k - 2 ∣ 1 := by
        have := Nat.dvd_sub hdvd (dvd_refl (k - 2))
        rwa [show k - 1 - (k - 2) = 1 by omega] at this
      have := Nat.dvd_one.mp h'
      have h2' := hpr.two_le
      omega
    · have hpr1 : (k - 1).Prime := by
        have := Nat.minFac_prime (show k - 1 ≠ 1 by omega)
        rwa [hc] at this
      exact ht ⟨hpr, hpr1⟩
  refine ⟨hnp, ?_⟩
  have hsq := Nat.minFac_sq_le_self (show 0 < k - 3 by omega) hnp
  have : pr n ^ 2 ≤ Nat.minFac (k - 3) ^ 2 := Nat.pow_le_pow_left h2 2
  omega

/-- If an admissible `k` exists, then `A242720 n ≥ prime(n)^2 + 3`. -/
theorem A242720_lower (n : ℕ)
    (hne : {k : ℕ | 4 ≤ k ∧ Even k ∧ ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧
      Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ pr n ≤ Nat.minFac (k - 3)}.Nonempty) :
    pr n ^ 2 + 3 ≤ A242720 n := by
  obtain ⟨h4, -, ht, h1, h2⟩ := Nat.sInf_mem hne
  exact (admissible_lower n _ h4 ht h1 h2).2

end RoughPairsUp
