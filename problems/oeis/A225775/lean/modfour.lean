import Mathlib
open ArithmeticFunction

lemma mod_four_mul_two (a b : ℕ) (h : (a * b) % 4 = 2) :
    (a % 4 = 2 ∧ Odd b) ∨ (Odd a ∧ b % 4 = 2) := by
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  rw [Nat.mul_mod] at h
  simp only [Nat.odd_iff]
  interval_cases ha' : a % 4 <;> interval_cases hb' : b % 4 <;> simp_all <;> omega

lemma sigma_prime_pow_mod_two {p e : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    sigma 1 (p ^ e) % 2 = (e + 1) % 2 := by
  have hpmod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp₂
  rw [sigma_one_apply_prime_pow hp, Finset.sum_nat_mod]
  simp [Nat.pow_mod, hpmod]

lemma sigma_two_pow_odd (e : ℕ) : Odd (sigma 1 (2 ^ e)) := by
  rw [Nat.odd_iff, sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      simp [Nat.pow_mod]

lemma mod_four_sigma_prime_pow {p e : ℕ} (hp : p.Prime) (h : sigma 1 (p ^ e) % 4 = 2) :
    ∃ a : ℕ, p ^ e = p * a * a := by
  have hp₂ : p ≠ 2 := by
    rintro rfl
    have := Nat.odd_iff.mp (sigma_two_pow_odd e)
    omega
  have he : Odd e := by
    have := sigma_prime_pow_mod_two (e := e) hp hp₂
    rw [Nat.odd_iff]
    omega
  obtain ⟨r, hr⟩ := he
  refine ⟨p ^ r, ?_⟩
  rw [hr, pow_add, two_mul r, pow_add]
  ring
