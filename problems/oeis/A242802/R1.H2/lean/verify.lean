import Mathlib

namespace OMA.S_oeis_a242802
noncomputable def nthPrime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

def InA242754 (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ q : ℕ, Nat.Prime q ∧ q < nthPrime k ∧ (k * q) % nthPrime k = 1

end OMA.S_oeis_a242802

namespace OMA.S_oeis_a242754
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

def T (k : ℕ) : Prop :=
  0 < k ∧ ∃ p : ℕ, p.Prime ∧ p < pr k ∧ k * p ≡ 1 [MOD pr k]

end OMA.S_oeis_a242754

namespace OMA.S_oeis_a242755
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q < p ∧ Nat.primeCounting p * q ≡ 1 [MOD p]

end OMA.S_oeis_a242755

namespace OMA.R_oeis_a242802_R1
open OMA.S_oeis_a242802
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p : ℕ, Nat.Prime p ∧ p < n ∧ InA242754 (n - p)
end OMA.R_oeis_a242802_R1

namespace OMA.SunInverse

open S_oeis_a242802 R_oeis_a242802_R1

/-- A block of B + 1 consecutive composites ending above 3000. -/
theorem gap (B : ℕ) :
    ∃ N : ℕ, 3000 < N ∧ ∀ p : ℕ, p.Prime → p < N → B < N - p := by
  let t := B + 2
  let F := 3001 * t.factorial
  have hf : 3001 ≤ F := Nat.le_mul_of_pos_right _ (Nat.factorial_pos t)
  refine ⟨F + t, by omega, ?_⟩
  intro p hp hlt
  by_contra! hsmall
  have hd : p - F ∣ t.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hF : p - F ∣ F := dvd_mul_of_dvd_right hd 3001
  have hdiv : p - F ∣ p := by
    simpa only [Nat.add_sub_of_le (show F ≤ p by omega)] using
      dvd_add hF (dvd_refl (p - F))
  exact Nat.not_prime_of_dvd_of_ne hdiv (by omega) (by omega) hp

/-- The equality in the shift predicate has the same meaning as the
congruence in the separate infinitude problem. -/
theorem shift_iff (k : ℕ) : InA242754 k ↔ S_oeis_a242754.T k := by
  have h : 1 < nthPrime k := (Nat.prime_nth_prime (k - 1)).one_lt
  unfold InA242754 S_oeis_a242754.T
  change (1 ≤ k ∧ _) ↔
    (1 ≤ k ∧ ∃ q, Nat.Prime q ∧ q < nthPrime k ∧ k * q % nthPrime k = 1 % nthPrime k)
  rw [Nat.mod_eq_of_lt h]

/-- H2 implies the infinitude conjecture for OEIS A242754. -/
theorem infinite_indices (h : H2) :
    Set.Infinite {k : ℕ | S_oeis_a242754.T k} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN, hgap⟩ := gap B
  obtain ⟨p, hp, hlt, hk⟩ := h N hN
  exact ⟨N - p, (shift_iff _).mp hk, hgap p hp hlt⟩

theorem count_nth {k : ℕ} (hk : 0 < k) :
    Nat.primeCounting (nthPrime k) = k := by
  unfold nthPrime Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ_eq_succ_count (Nat.prime_nth_prime (k - 1))]
  change Nat.primeCounting' (Nat.nth Nat.Prime (k - 1)) + 1 = k
  rw [Nat.primeCounting'_nth_eq]
  omega

/-- H2 implies the prime-counting version of the conjecture, OEIS A242755. -/
theorem infinite_moduli (h : H2) :
    Set.Infinite {r : ℕ | S_oeis_a242755.T r} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, hB⟩ := (infinite_indices h).exists_gt B
  obtain ⟨hkpos, q, hq, hlt, hmod⟩ := hk
  refine ⟨nthPrime k, ⟨Nat.prime_nth_prime _, q, hq, hlt, ?_⟩, ?_⟩
  · rw [count_nth hkpos]
    exact hmod
  · unfold nthPrime
    have := Nat.add_two_le_nth_prime (k - 1)
    omega

end OMA.SunInverse
#print axioms OMA.SunInverse.gap
#print axioms OMA.SunInverse.shift_iff
#print axioms OMA.SunInverse.infinite_indices
#print axioms OMA.SunInverse.count_nth
#print axioms OMA.SunInverse.infinite_moduli
#check OMA.SunInverse.infinite_indices
#check OMA.SunInverse.infinite_moduli
