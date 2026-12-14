import Mathlib

namespace OMA.A225775
open ArithmeticFunction

lemma odd_sigma_prime_pow_exponent {p e : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : Odd (sigma 1 (p ^ e))) : Even e := by
  rw [sigma_one_apply_prime_pow hp, Nat.odd_iff] at h
  have hpmod : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    rcases this with h | h
    · contradiction
    · exact h
  rw [Finset.sum_nat_mod] at h
  simp only [Nat.pow_mod, hpmod, one_pow, Nat.one_mod, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one] at h
  exact Nat.even_iff.mpr (by omega)

lemma power_square_or_twice (p e : ℕ) (h : p = 2 ∨ Even e) :
    ∃ a : ℕ, p ^ e = a * a ∨ p ^ e = 2 * a * a := by
  rcases h with rfl | he
  · rcases Nat.even_or_odd e with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨2 ^ r, Or.inl ?_⟩
      rw [hr, pow_add]
    · refine ⟨2 ^ r, Or.inr ?_⟩
      rw [hr, pow_add, two_mul r, pow_add]
      ring
  · obtain ⟨r, hr⟩ := he
    refine ⟨p ^ r, Or.inl ?_⟩
    rw [hr, pow_add]

lemma odd_sigma_square_or_twice (n : ℕ) (h : Odd (sigma 1 n)) :
    ∃ a : ℕ, n = a * a ∨ n = 2 * a * a := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at h
  | prime_pow p e hp =>
      apply power_square_or_twice
      by_cases hp₂ : p = 2
      · exact Or.inl hp₂
      · exact Or.inr (odd_sigma_prime_pow_exponent hp hp₂ h)
  | coprime a b ha₁ hb₁ hab ha hb =>
      rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at h
      obtain ⟨r, hr | hr⟩ := ha h.1 <;>
        obtain ⟨s, hs | hs⟩ := hb h.2
      · exact ⟨r * s, Or.inl (by rw [hr, hs]; ring)⟩
      · exact ⟨r * s, Or.inr (by rw [hr, hs]; ring)⟩
      · exact ⟨r * s, Or.inr (by rw [hr, hs]; ring)⟩
      · exact ⟨2 * r * s, Or.inl (by rw [hr, hs]; ring)⟩

end OMA.A225775
