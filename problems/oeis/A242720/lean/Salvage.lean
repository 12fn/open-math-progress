import Mathlib

namespace A242720Salvage

/-- Copy of `OMA.S_oeis_a242720.pr`: prime(k) with prime(1) = 2. -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A semiprime `q * r` with odd primes `q ≤ r` whose shift `q * r + 2` is prime gives the
admissible even number `k = q * r + 3` for every threshold `p ≤ q`. -/
theorem witness_of_semiprime {p q r B : ℕ} (hq : q.Prime) (hr : r.Prime) (hq3 : 3 ≤ q)
    (hpq : p ≤ q) (hqr : q ≤ r) (hP : (q * r + 2).Prime) (hB : q * r + 3 ≤ B) :
    ∃ k : ℕ, Even k ∧ k ≤ B ∧ ¬ ((k - 3).Prime ∧ (k - 1).Prime) ∧
      Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ p ≤ Nat.minFac (k - 3) := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hmin : Nat.minFac (q * r) = q := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r)
    · have hne : q * r ≠ 1 := by
        have := Nat.mul_le_mul hq3 (le_trans hq3 hqr); omega
      have hm := Nat.minFac_prime hne
      rcases (Nat.Prime.dvd_mul hm).1 (Nat.minFac_dvd (q * r)) with h | h
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hm hq).1 h).symm
      · exact hqr.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hm hr).1 h).symm)
  refine ⟨q * r + 3, ?_, hB, ?_, ?_, ?_⟩
  · have : Odd (q * r) := hqodd.mul hrodd
    exact this.add_odd (by decide)
  · rintro ⟨h, -⟩
    simp only [Nat.add_sub_cancel] at h
    exact Nat.not_prime_mul (by omega) (by omega) h
  · have h1 : q * r + 3 - 3 = q * r := by omega
    have h2 : q * r + 3 - 1 = q * r + 2 := by omega
    rw [h1, h2, hmin, hP.minFac_eq]
    nlinarith
  · have h1 : q * r + 3 - 3 = q * r := by omega
    rw [h1, hmin]; exact hpq

/-- `prime(n)` is a prime. -/
theorem pr_prime (n : ℕ) : (pr n).Prime := Nat.prime_nth_prime _

/-- `prime(n) ≥ 3` for `n ≥ 2`. -/
theorem three_le_pr {n : ℕ} (hn : 2 ≤ n) : 3 ≤ pr n := by
  have h : Nat.nth Nat.Prime 1 ≤ Nat.nth Nat.Prime (n - 1) :=
    (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
  rw [Nat.nth_prime_one_eq_three] at h
  exact h

/-- Reduction: the quartic bound follows from the existence, for every prime `p ≥ 3`, of primes
`p ≤ q ≤ r` with `q * r + 2` prime and `q * r + 3 ≤ p ^ 4`. -/
theorem main_of_semiprime_shift
    (H : ∀ p : ℕ, p.Prime → 3 ≤ p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧
      (q * r + 2).Prime ∧ q * r + 3 ≤ p ^ 4) :
    ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, Even k ∧ k ≤ pr n ^ 4 ∧ ¬ ((k - 3).Prime ∧ (k - 1).Prime) ∧
      Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ pr n ≤ Nat.minFac (k - 3) := by
  intro n hn
  obtain ⟨q, r, hq, hr, hpq, hqr, hP, hB⟩ := H (pr n) (pr_prime n) (three_le_pr hn)
  exact witness_of_semiprime hq hr ((three_le_pr hn).trans hpq) hpq hqr hP hB

/-- The first values: thresholds 3, 5, 7, 11, 13 (witnesses 12, 38, 80, 212, 224). -/
theorem small_thresholds (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (h13 : p ≤ 13) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ (q * r + 2).Prime ∧ q * r + 3 ≤ p ^ 4 := by
  interval_cases p
  · exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end A242720Salvage

#print axioms A242720Salvage.witness_of_semiprime
#print axioms A242720Salvage.main_of_semiprime_shift
#print axioms A242720Salvage.small_thresholds
