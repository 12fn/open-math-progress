import Mathlib

namespace OMA.S_oeis_a225775
def antisigma (n : ℕ) : ℕ := n * (n + 1) / 2 - ArithmeticFunction.sigma 1 n
end OMA.S_oeis_a225775

namespace OMA.A225775
open OMA.S_oeis_a225775 ArithmeticFunction

lemma consecutive_implies_repeat (k : ℕ)
    (h : ∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k) :
    ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k := by
  obtain ⟨x, hx, h₁, h₂⟩ := h
  exact ⟨x, x + 1, hx, by omega, by omega, h₁, h₂⟩

lemma sigma_le_tri (n : ℕ) : sigma 1 n ≤ n * (n + 1) / 2 := by
  rw [sigma_one_apply]
  have h : n.divisors ⊆ Finset.range (n + 1) := by
    intro d hd
    exact Finset.mem_range.mpr (by have := Nat.divisor_le hd; omega)
  have hs := Finset.sum_le_sum_of_subset h (f := fun d : ℕ => d)
  simpa [Finset.sum_range_id, Nat.mul_comm] using hs

lemma antisigma_add_sigma (n : ℕ) : antisigma n + sigma 1 n = n * (n + 1) / 2 := by
  exact Nat.sub_add_cancel (sigma_le_tri n)

lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  exact Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)

lemma equal_iff_sigma_equation (n m : ℕ) :
    antisigma n = antisigma m ↔
      n * (n + 1) + 2 * sigma 1 m = m * (m + 1) + 2 * sigma 1 n := by
  have hn := antisigma_add_sigma n
  have hm := antisigma_add_sigma m
  have hn₂ := two_mul_tri n
  have hm₂ := two_mul_tri m
  constructor <;> intro h <;> nlinarith

lemma equal_gap_iff (n d : ℕ) :
    antisigma n = antisigma (n + d) ↔
      2 * sigma 1 (n + d) = 2 * sigma 1 n + d * (2 * n + d + 1) := by
  rw [equal_iff_sigma_equation]
  constructor <;> intro h <;> nlinarith

lemma sigma_ge_self (n : ℕ) : n ≤ sigma 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma sigma_ge_succ {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ sigma 1 n := by
  rw [sigma_one_apply]
  have h : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have hs := Finset.sum_le_sum_of_subset h (f := fun d : ℕ => d)
  simpa [Finset.sum_pair (by omega : (1 : ℕ) ≠ n), Nat.add_comm] using hs

lemma collision_gap_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (h : antisigma n = antisigma (n + d)) :
    3 * (n + d) ≤ sigma 1 (n + d) + 3 := by
  have he := (equal_gap_iff n d).mp h
  have hs := sigma_ge_self n
  have hp : 0 ≤ (d - 2) * (2 * n + d - 1) := Nat.zero_le _
  have hd' : d = (d - 2) + 2 := by omega
  nlinarith

lemma sigma_le_self_add_half_tri (n : ℕ) :
    sigma 1 n ≤ n + (n / 2) * (n / 2 + 1) / 2 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : n.properDivisors ⊆ Finset.range (n / 2 + 1) := by
    intro d hd
    have hpos := Nat.one_lt_of_mem_properDivisors hd
    obtain ⟨k, hk, he⟩ := (Nat.mem_properDivisors_iff_exists (by omega : n ≠ 0)).mp hd
    have hle : 2 * d ≤ n := by nlinarith
    exact Finset.mem_range.mpr (by omega)
  have hs := Finset.sum_le_sum_of_subset h (f := fun d : ℕ => d)
  simp only [Finset.sum_range_id, Nat.add_sub_cancel] at hs
  rw [Nat.mul_comm (n / 2 + 1) (n / 2)] at hs
  omega

lemma antisigma_grows_past_double {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n < m) :
    antisigma n < antisigma m := by
  have hn₁ := antisigma_add_sigma n
  have hm₁ := antisigma_add_sigma m
  have hn₂ := two_mul_tri n
  have hm₂ := two_mul_tri m
  have hs := sigma_le_self_add_half_tri m
  have hs₂ := two_mul_tri (m / 2)
  have hd : 2 * (m / 2) ≤ m ∧ m ≤ 2 * (m / 2) + 1 := by omega
  have hnσ := sigma_ge_self n
  have hmn : n + 1 ≤ m / 2 ∨ m = 2 * n + 1 := by omega
  rcases hmn with hmn | hmn
  · have hp : n * n ≤ (m / 2 - 1) * (m / 2 - 1) := Nat.mul_self_le_mul_self (by omega)
    have hp' : 0 ≤ (m - 2 * (m / 2)) * (m + 2 * (m / 2)) := Nat.zero_le _
    nlinarith
  · subst m
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [hdiv] at hs hs₂ hd
    nlinarith

lemma equal_input_le_double {n m : ℕ} (hn : 1 ≤ n)
    (h : antisigma n = antisigma m) : m ≤ 2 * n := by
  by_contra hc
  have := antisigma_grows_past_double hn (by omega : 2 * n < m)
  omega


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

lemma gap_two_forces_square {n : ℕ} (h : antisigma n = antisigma (n + 2)) :
    (∃ a : ℕ, n = a * a ∨ n = 2 * a * a) ∨
    (∃ a : ℕ, n + 2 = a * a ∨ n + 2 = 2 * a * a) := by
  have he := (equal_gap_iff n 2).mp h
  by_cases hn : Odd (sigma 1 n)
  · exact Or.inl (odd_sigma_square_or_twice n hn)
  · apply Or.inr
    apply odd_sigma_square_or_twice
    rw [Nat.odd_iff] at *
    omega

lemma input_le_antisigma_add_one {n : ℕ} (hn : 3 ≤ n) :
    n ≤ antisigma n + 1 := by
  have h₁ := antisigma_add_sigma n
  have h₂ := two_mul_tri n
  have h₃ := sigma_le_self_add_half_tri n
  have h₄ := two_mul_tri (n / 2)
  have hd : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hd with hd | hd
  · have hq : 2 ≤ n / 2 := by omega
    have hp := Nat.zero_le ((3 * (n / 2) - 1) * (n / 2 - 2))
    nlinarith
  · have hq : 1 ≤ n / 2 := by omega
    have hp := Nat.zero_le ((n / 2) * (n / 2 - 1))
    nlinarith

lemma fiber_bound {n k : ℕ} (h : antisigma n = k) : n ≤ k + 2 := by
  by_cases hn : n ≤ 2
  · omega
  · have := input_le_antisigma_add_one (by omega : 3 ≤ n)
    omega

lemma antisigma_eq_zero_iff (n : ℕ) : antisigma n = 0 ↔ n ≤ 2 := by
  constructor
  · intro h
    exact fiber_bound h
  · intro h
    interval_cases n <;> decide

open Finset

lemma dyadic_reciprocal_sum_bound (n L : ℕ) :
    ∑ d ∈ Ico 1 (2 ^ L), n / d ≤ L * n := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hp : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
      have he : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by simp [pow_succ, Nat.mul_two]
      have hsplit := Finset.sum_Ico_consecutive (fun d => n / d) hp (by omega : 2 ^ L ≤ 2 ^ L + 2 ^ L)
      have hb : (∑ d ∈ Ico (2 ^ L) (2 ^ L + 2 ^ L), n / d) ≤ n := by
        calc
          _ ≤ ∑ d ∈ Ico (2 ^ L) (2 ^ L + 2 ^ L), n / 2 ^ L := by
            apply Finset.sum_le_sum
            intro d hd
            exact Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 hp
          _ = 2 ^ L * (n / 2 ^ L) := by simp
          _ ≤ n := Nat.mul_div_le _ _
      rw [he, Nat.add_mul, one_mul]
      omega

lemma sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) :
    ArithmeticFunction.sigma 1 n ≤ L * n := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  simp only [pow_one]
  have hsub : n.divisors ⊆ Ico 1 (2 ^ L) := by
    intro d hd
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,
      lt_of_le_of_lt (Nat.divisor_le hd) hn⟩
  exact (Finset.sum_le_sum_of_subset hsub).trans (dyadic_reciprocal_sum_bound n L)

lemma collision_gap_lt_two_mul {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h : antisigma n = antisigma (n + d)) (hs : sigma 1 (n + d) ≤ L * (n + d)) :
    d < 2 * L := by
  have he := (equal_gap_iff n d).mp h
  by_contra hc
  have hdL : 2 * L ≤ d := by omega
  have hp := Nat.mul_le_mul_right (n + d) hdL
  have hp' : 0 < d * (n + 1) := Nat.mul_pos hd (by omega)
  nlinarith

lemma equal_gap_lt_dyadic {n d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h : antisigma n = antisigma (n + d)) (hL : n + d < 2 ^ L) :
    d < 2 * L :=
  collision_gap_lt_two_mul hn hd h (sigma_le_dyadic_bound hL)

end OMA.A225775
