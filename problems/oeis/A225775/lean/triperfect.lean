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

lemma prime_square_mul_square {n m : ℕ}
    (hn : ∃ p a : ℕ, p.Prime ∧ (n = p * a * a ∨ n = 2 * p * a * a))
    (hm : ∃ a : ℕ, m = a * a ∨ m = 2 * a * a) :
    ∃ p a : ℕ, p.Prime ∧ (n * m = p * a * a ∨ n * m = 2 * p * a * a) := by
  obtain ⟨p, r, hp, hr | hr⟩ := hn <;> obtain ⟨s, hs | hs⟩ := hm
  · exact ⟨p, r * s, hp, Or.inl (by rw [hr, hs]; ring)⟩
  · exact ⟨p, r * s, hp, Or.inr (by rw [hr, hs]; ring)⟩
  · exact ⟨p, r * s, hp, Or.inr (by rw [hr, hs]; ring)⟩
  · exact ⟨p, 2 * r * s, hp, Or.inl (by rw [hr, hs]; ring)⟩

lemma sigma_mod_four_two_prime_square (n : ℕ) (h : sigma 1 n % 4 = 2) :
    ∃ p a : ℕ, p.Prime ∧ (n = p * a * a ∨ n = 2 * p * a * a) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at h
  | prime_pow p e hp =>
      obtain ⟨a, ha⟩ := mod_four_sigma_prime_pow hp h
      exact ⟨p, a, hp, Or.inl ha⟩
  | coprime a b ha₁ hb₁ hab ha hb =>
      rw [isMultiplicative_sigma.map_mul_of_coprime hab] at h
      obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := mod_four_mul_two _ _ h
      · exact prime_square_mul_square (ha h₁) (odd_sigma_square_or_twice b h₂)
      · simpa [Nat.mul_comm a b] using
          prime_square_mul_square (hb h₂) (odd_sigma_square_or_twice a h₁)

lemma gap_four_prime_square {n : ℕ} (h : antisigma n = antisigma (n + 4))
    (hσ : sigma 1 (n + 4) % 4 = 0) :
    ∃ p a : ℕ, p.Prime ∧ (n = p * a * a ∨ n = 2 * p * a * a) := by
  apply sigma_mod_four_two_prime_square
  have he := (equal_gap_iff n 4).mp h
  omega

lemma equal_input_near {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : antisigma n = antisigma m) (hL : 2 * n < 2 ^ L) :
    n < m + 2 * L ∧ m < n + 2 * L := by
  have hLp : 1 ≤ L := by
    by_contra hc
    have : L = 0 := by omega
    simp [this] at hL
    omega
  have hm₂ := equal_input_le_double hn h
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · have he : n + (m - n) = m := by omega
    have hg := equal_gap_lt_dyadic hn (by omega : 1 ≤ m - n)
      (by simpa [he] using h) (by omega : n + (m - n) < 2 ^ L)
    omega
  · omega
  · have he : m + (n - m) = n := by omega
    have hg := equal_gap_lt_dyadic hm (by omega : 1 ≤ n - m)
      (by simpa [he] using h.symm) (by omega : m + (n - m) < 2 ^ L)
    omega

lemma disproof_of_finite_window {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hne : n ≠ m) (heq : antisigma n = antisigma m) (hL : 2 * n < 2 ^ L)
    (hcheck : ∀ x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L),
      antisigma x ≠ antisigma n ∨ antisigma (x + 1) ≠ antisigma n) :
    ¬ (∀ k : ℕ, (∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k) ↔
      (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k)) := by
  intro hmain
  obtain ⟨x, hx, hx₁, hx₂⟩ := (hmain (antisigma n)).mpr ⟨n, m, hn, hm, hne, rfl, heq.symm⟩
  have hnear := equal_input_near hn hx hx₁.symm hL
  have hmem : x ∈ Finset.Ico (n - 2 * L + 1) (n + 2 * L) := by
    rw [Finset.mem_Ico]
    omega
  rcases hcheck x hmem with hc | hc
  · exact hc hx₁
  · exact hc hx₂

lemma sigma_two_pow_add_one (e : ℕ) : sigma 1 (2 ^ e) + 1 = 2 * 2 ^ e := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ]
      simp only [pow_succ] at *
      omega

lemma prime_consecutive_only_five {p : ℕ} (hp : p.Prime)
    (h : antisigma p = antisigma (p + 1)) : p = 5 := by
  have hσp : sigma 1 p = p + 1 := by simp [sigma_one_apply, hp.sum_divisors]
  have he := (equal_gap_iff p 1).mp h
  have hperfect : sigma 1 (p + 1) = 2 * (p + 1) := by omega
  have hp₂ : p ≠ 2 := by
    rintro rfl
    have : antisigma 2 ≠ antisigma 3 := by decide
    exact this h
  have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp₂)
  obtain ⟨e, u, huodd, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p + 1 ≠ 0)
  have hep : 1 ≤ e := by
    by_contra hc
    have he₀ : e = 0 := by omega
    simp [he₀] at hfactor
    have hu := Nat.odd_iff.mp huodd
    have hp' := Nat.odd_iff.mp hpodd
    omega
  let a := 2 ^ e
  let s := sigma 1 a
  have ha : 2 ≤ a := by
    dsimp [a]
    exact Nat.le_self_pow (by omega : e ≠ 0) 2
  have hs : s + 1 = 2 * a := sigma_two_pow_add_one e
  have hspos : 0 < s := by omega
  have hu : 0 < u := by
    by_contra hc
    have hu₀ : u = 0 := by omega
    simp [hu₀] at hfactor
  have hcop : Nat.Coprime a u := huodd.coprime_two_left.pow_left e
  have heq : s * sigma 1 u = (s + 1) * u := by
    rw [hfactor, isMultiplicative_sigma.map_mul_of_coprime hcop] at hperfect
    change s * sigma 1 u = 2 * (a * u) at hperfect
    rw [hs]
    simpa [Nat.mul_assoc] using hperfect
  have hsu : s ∣ u := (show Nat.Coprime s (s + 1) by simp).dvd_of_dvd_mul_left ⟨sigma 1 u, heq.symm⟩
  obtain ⟨v, huv⟩ := hsu
  have hvpos : 0 < v := by
    by_contra hc
    have hv₀ : v = 0 := by omega
    simp [hv₀] at huv
    omega
  have hsig : sigma 1 (s * v) = (s + 1) * v := by
    apply Nat.eq_of_mul_eq_mul_left hspos
    rw [huv] at heq
    nlinarith only [heq]
  have hsum : ∑ d ∈ (s * v).properDivisors, d = v := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_mul, one_mul] at hsig
    omega
  have hvone : v = 1 := by
    have hdiv : (∑ d ∈ (s * v).properDivisors, d) ∣ s * v := by
      rw [hsum]
      exact dvd_mul_left v s
    have hd := Nat.sum_properDivisors_dvd hdiv
    rw [hsum] at hd
    rcases hd with hd | hd
    · exact hd
    · have hs₃ : 3 ≤ s := by omega
      nlinarith only [hd, hvpos, Nat.mul_le_mul_right v hs₃]
  have hpu : p + 1 = a * s := by simpa [huv, hvone] using hfactor
  have hfac : p = (a - 1) * (2 * a + 1) := by
    have ha' : a - 1 + 1 = a := by omega
    nlinarith only [hpu, congrArg (fun x => a * x) hs,
      congrArg (fun x => x * (2 * a + 1)) ha']
  have hd : a - 1 ∣ p := ⟨2 * a + 1, hfac⟩
  rcases (Nat.dvd_prime hp).mp hd with hsmall | hlarge
  · have ha₂ : a = 2 := by omega
    rw [ha₂] at hpu hs
    omega
  · rw [hlarge] at hfac
    have hpos : 0 < p * a := Nat.mul_pos hp.pos (by omega)
    nlinarith only [hfac, hpos]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma small_collisions_fin : ∀ n m : Fin 103,
    1 ≤ (n : ℕ) → 1 ≤ (m : ℕ) → n ≠ m → antisigma n = antisigma m →
    (n = 1 ∧ m = 2) ∨ (n = 2 ∧ m = 1) ∨ (n = 5 ∧ m = 6) ∨ (n = 6 ∧ m = 5) := by
  decide

lemma small_collisions (n m : ℕ) (hn : n ≤ 102) (hm : m ≤ 102) :
    1 ≤ n → 1 ≤ m → n ≠ m → antisigma n = antisigma m →
    (n = 1 ∧ m = 2) ∨ (n = 2 ∧ m = 1) ∨ (n = 5 ∧ m = 6) ∨ (n = 6 ∧ m = 5) := by
  simpa [Fin.ext_iff] using small_collisions_fin ⟨n, by omega⟩ ⟨m, by omega⟩

lemma main_small_values (k : ℕ) (hk : k ≤ 100) :
    (∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k) ↔
      (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k) := by
  constructor
  · exact consecutive_implies_repeat k
  · rintro ⟨n, m, hn, hm, hne, hnk, hmk⟩
    have hn' := fiber_bound hnk
    have hm' := fiber_bound hmk
    have hc := small_collisions n m (by omega) (by omega) hn hm hne (hnk.trans hmk.symm)
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by omega, hnk, hmk⟩
    · exact ⟨1, by omega, hmk, hnk⟩
    · exact ⟨5, by omega, hnk, hmk⟩
    · exact ⟨5, by omega, hmk, hnk⟩


lemma main_of_no_far_collisions
    (hfar : ∀ n d : ℕ, 1 ≤ n → 2 ≤ d → antisigma n ≠ antisigma (n + d)) :
    ∀ k : ℕ, (∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k) ↔
      (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k) := by
  intro k
  constructor
  · exact consecutive_implies_repeat k
  · rintro ⟨n, m, hn, hm, hne, hnk, hmk⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hadj : m = n + 1 := by
        by_contra hc
        apply hfar n (m - n) hn (by omega)
        simpa [Nat.add_sub_of_le hlt.le] using hnk.trans hmk.symm
      exact ⟨n, hn, hnk, by simpa [← hadj] using hmk⟩
    · have hadj : n = m + 1 := by
        by_contra hc
        apply hfar m (n - m) hm (by omega)
        simpa [Nat.add_sub_of_le hgt.le] using hmk.trans hnk.symm
      exact ⟨m, hm, hmk, by simpa [← hadj] using hnk⟩


lemma sigma_four_mul_prime {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    sigma 1 (4 * p) = 7 * (p + 1) := by
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    have := (Nat.dvd_prime hp).mp h
    rcases this with h | h <;> omega)
  have hc : Nat.Coprime 4 p := by simpa using hcop.pow_left 2
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  have hσp : sigma 1 p = p + 1 := by simp [sigma_one_apply, hp.sum_divisors]
  have hσ4 : sigma 1 4 = 7 := by decide
  rw [hσp, hσ4]

lemma four_prime_gap_four_iff {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    antisigma (4 * p) = antisigma (4 * p + 4) ↔
      4 * sigma 1 (4 * p + 4) + 24 = 23 * (4 * p + 4) := by
  rw [equal_gap_iff, sigma_four_mul_prime hp hp₂]
  constructor <;> intro h <;> omega

lemma prime_gap_two_iff {p : ℕ} (hp : p.Prime) :
    antisigma p = antisigma (p + 2) ↔ sigma 1 (p + 2) + 2 = 3 * (p + 2) := by
  have hσp : sigma 1 p = p + 1 := by simp [sigma_one_apply, hp.sum_divisors]
  rw [equal_gap_iff, hσp]
  constructor <;> intro h <;> omega


lemma even_gap_power_two_divisibility {n d r : ℕ} (hd : Even d)
    (hnσ : 2 ^ r ∣ sigma 1 n) (hmσ : 2 ^ r ∣ sigma 1 (n + d))
    (h : antisigma n = antisigma (n + d)) : 2 ^ (r + 1) ∣ d := by
  have hn₂ : 2 ^ (r + 1) ∣ 2 * sigma 1 n := by
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul_left 2 hnσ
  have hm₂ : 2 ^ (r + 1) ∣ 2 * sigma 1 (n + d) := by
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul_left 2 hmσ
  rw [(equal_gap_iff n d).mp h] at hm₂
  have hp : 2 ^ (r + 1) ∣ d * (2 * n + d + 1) :=
    (Nat.dvd_add_iff_right hn₂).mpr hm₂
  have hodd : Odd (2 * n + d + 1) := by
    rw [Nat.even_iff] at hd
    rw [Nat.odd_iff]
    omega
  exact (hodd.coprime_two_left.pow_left (r + 1)).dvd_of_dvd_mul_right hp

lemma even_gap_sigma_obstruction {n d r : ℕ} (hd : Even d)
    (hnot : ¬ 2 ^ (r + 1) ∣ d) (h : antisigma n = antisigma (n + d)) :
    ¬ 2 ^ r ∣ sigma 1 n ∨ ¬ 2 ^ r ∣ sigma 1 (n + d) := by
  by_contra hc
  push Not at hc
  exact hnot (even_gap_power_two_divisibility hd hc.1 hc.2 h)


lemma collision_larger_not_abundant {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (h : antisigma n = antisigma m) (hmσ : sigma 1 m ≤ 2 * m) :
    (n = 1 ∧ m = 2) ∨ (n = 5 ∧ m = 6) := by
  by_cases hn₁ : n = 1
  · left
    subst n
    have hmzero : antisigma m = 0 := by simpa [antisigma] using h.symm
    have hmle := (antisigma_eq_zero_iff m).mp hmzero
    omega
  have hn₂ : 2 ≤ n := by omega
  have hadj : m = n + 1 := by
    by_contra hc
    have hd : 2 ≤ m - n := by omega
    have hh : antisigma n = antisigma (n + (m - n)) := by
      simpa [Nat.add_sub_of_le hnm.le] using h
    have hb := collision_gap_bound hn hd hh
    have hsum : n + (m - n) = m := Nat.add_sub_of_le hnm.le
    rw [hsum] at hb
    omega
  have he : 2 * sigma 1 m = 2 * sigma 1 n + 2 * m := by
    have he := (equal_gap_iff n 1).mp (by simpa [hadj] using h)
    rw [← hadj] at he
    omega
  have hnσ := sigma_ge_succ hn₂
  have hnsig : sigma 1 n = n + 1 := by omega
  have hnprime : n.Prime := by
    apply Nat.sum_properDivisors_eq_one_iff_prime.mp
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hnsig
    omega
  have hn₅ := prime_consecutive_only_five hnprime (by simpa [hadj] using h)
  right
  omega

lemma sigma_prime_power_le {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) + 1 ≤ 2 * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ]
      have hp₂ := hp.two_le
      have hmul : 2 * p ^ e ≤ p ^ e * p := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (p ^ e) hp₂
      rw [pow_succ]
      omega

lemma prime_power_collision {n p e : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hnm : n < p ^ e) (h : antisigma n = antisigma (p ^ e)) :
    n = 1 ∧ p ^ e = 2 := by
  have hs := sigma_prime_power_le (e := e) hp
  rcases collision_larger_not_abundant hn hnm h (by omega) with hc | hc
  · exact hc
  · obtain ⟨hn₅, hm₆⟩ := hc
    rw [hm₆] at hs
    have : sigma 1 6 = 12 := by decide
    omega

def SigmaOddResidue (n s : ℕ) : Prop :=
  n % 8 = 1 ∨ (n % 8 = 3 ∧ s % 4 = 0) ∨
    (n % 8 = 5 ∧ s % 2 = 0) ∨ (n % 8 = 7 ∧ s % 8 = 0)

lemma prime_add_one_dvd_odd_sigma (p k : ℕ) :
    p + 1 ∣ ∑ i ∈ Finset.range (2 * k + 2), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
    rw [he, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : p + 1 ∣ p ^ (2 * k + 2) + p ^ (2 * k + 2 + 1) := by
      refine ⟨p ^ (2 * k + 2), ?_⟩
      rw [pow_succ]
      ring
    simpa [Nat.add_assoc] using Nat.dvd_add ih hpair

lemma odd_square_mod_eight {p : ℕ} (hp : Odd p) : p ^ 2 % 8 = 1 := by
  have hp' := Nat.odd_iff.mp hp
  have hrem : p % 8 < 8 := Nat.mod_lt _ (by decide)
  have hpmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hpmod with h | h | h | h <;> simp [Nat.pow_mod, h]

lemma odd_power_mod_eight {p k : ℕ} (hp : Odd p) :
    p ^ (2 * k + 1) % 8 = p % 8 := by
  have hs := odd_square_mod_eight hp
  rw [pow_succ, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod, hs]

lemma sigma_odd_prime_power_residue {p e : ℕ} (hp : p.Prime) (hodd : Odd (p ^ e)) :
    SigmaOddResidue (p ^ e) (sigma 1 (p ^ e)) := by
  by_cases he : e = 0
  · subst e
    exact Or.inl (by simp)
  have hpodd : Odd p := by
    exact (Nat.odd_pow_iff he).mp hodd
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have heq : e = 2 * k := by omega
    rw [heq, pow_mul]
    simp [Nat.pow_mod, odd_square_mod_eight hpodd]
  · have heq : e = 2 * k + 1 := by omega
    have hsig : p + 1 ∣ sigma 1 (p ^ e) := by
      rw [sigma_one_apply_prime_pow hp, heq]
      exact prime_add_one_dvd_odd_sigma p k
    have hnmod : p ^ e % 8 = p % 8 := by
      rw [heq]
      exact odd_power_mod_eight hpodd
    have hpmod := Nat.odd_iff.mp hpodd
    have hrem : p % 8 < 8 := Nat.mod_lt _ (by decide)
    have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hcases with h | h | h | h
    · exact Or.inl (hnmod.trans h)
    · right; left
      refine ⟨hnmod.trans h, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
      apply dvd_trans (show 4 ∣ p + 1 from Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hsig
    · right; right; left
      refine ⟨hnmod.trans h, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
      apply dvd_trans (show 2 ∣ p + 1 from Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hsig
    · right; right; right
      refine ⟨hnmod.trans h, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
      apply dvd_trans (show 8 ∣ p + 1 from Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hsig


lemma sigmaOddResidue_mod (n s : ℕ) :
    SigmaOddResidue n s ↔ SigmaOddResidue (n % 8) (s % 8) := by
  simp only [SigmaOddResidue, Nat.mod_mod,
    Nat.mod_mod_of_dvd s (by decide : 4 ∣ 8),
    Nat.mod_mod_of_dvd s (by decide : 2 ∣ 8)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sigmaOddResidue_mul_fin : ∀ a b s t : Fin 8,
    SigmaOddResidue a s → SigmaOddResidue b t →
      SigmaOddResidue ((a : ℕ) * b) ((s : ℕ) * t) := by
  unfold SigmaOddResidue
  decide

lemma sigmaOddResidue_mul {a b s t : ℕ} (ha : SigmaOddResidue a s)
    (hb : SigmaOddResidue b t) : SigmaOddResidue (a * b) (s * t) := by
  have hh := sigmaOddResidue_mul_fin
    ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩
    ⟨s % 8, Nat.mod_lt _ (by decide)⟩ ⟨t % 8, Nat.mod_lt _ (by decide)⟩
    ((sigmaOddResidue_mod a s).mp ha) ((sigmaOddResidue_mod b t).mp hb)
  apply (sigmaOddResidue_mod (a*b) (s*t)).mpr
  apply (sigmaOddResidue_mod _ _).mp at hh
  simpa [Nat.mul_mod] using hh

lemma sigma_odd_residue (n : ℕ) (hn : Odd n) : SigmaOddResidue n (sigma 1 n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at hn
  | prime_pow p e hp => exact sigma_odd_prime_power_residue hp hn
  | coprime a b ha₁ hb₁ hab ha hb =>
    rw [Nat.odd_mul] at hn
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    exact sigmaOddResidue_mul (ha hn.1) (hb hn.2)

lemma sigma_mod_eight_of_seven {n : ℕ} (hn : n % 8 = 7) : sigma 1 n % 8 = 0 := by
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hr := sigma_odd_residue n hodd
  simp [SigmaOddResidue, hn] at hr
  exact hr


lemma gap_two_mod_eight {n : ℕ} (hn : (n + 2) % 8 = 1)
    (h : antisigma n = antisigma (n + 2)) : sigma 1 (n + 2) % 8 = 1 := by
  have hn' : n % 8 = 7 := by omega
  have hs := sigma_mod_eight_of_seven hn'
  have he := (equal_gap_iff n 2).mp h
  omega


lemma sigma_le_add_three_prime {n : ℕ} (hn : 5 ≤ n)
    (hs : sigma 1 n ≤ n + 3) : n.Prime := by
  by_contra hp
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
  have ha₂ : 2 ≤ a := by
    by_contra hc
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  have hb₂ : 2 ≤ b := by
    by_contra hc
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  have hsum : ∑ d ∈ n.properDivisors, d ≤ 3 := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
    omega
  have hsmall : ∀ d : ℕ, 2 ≤ d → d ∈ n.properDivisors → d ≤ 2 := by
    intro d hd hdn
    have hsubset : ({1, d} : Finset ℕ) ⊆ n.properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
      · exact hdn
    have hh := Finset.sum_le_sum_of_subset hsubset (f := fun d : ℕ => d)
    simp only [Finset.sum_pair (by omega : (1 : ℕ) ≠ d)] at hh
    omega
  have ha' := hsmall a ha₂ (Nat.mem_properDivisors.mpr ⟨⟨b, hab.symm⟩, ha⟩)
  have hb' := hsmall b hb₂ (Nat.mem_properDivisors.mpr ⟨⟨a, by nlinarith [hab]⟩, hb⟩)
  nlinarith

lemma low_abundance_far_collision {n d : ℕ} (hn : 5 ≤ n) (hd : 2 ≤ d)
    (h : antisigma n = antisigma (n + d)) (hs : sigma 1 (n + d) ≤ 3 * (n + d)) :
    d = 2 ∧ n.Prime ∧ sigma 1 (n + d) + 2 = 3 * (n + d) := by
  have he := (equal_gap_iff n d).mp h
  have hnσ := sigma_ge_succ (show 2 ≤ n by omega)
  have hd₂ : d = 2 := by
    by_contra hc
    have hd₃ : 3 ≤ d := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hd₃
    have hnt : 0 ≤ n * t := Nat.zero_le _
    have htt : 0 ≤ t * t := Nat.zero_le _
    rw [ht] at he hs
    nlinarith
  subst d
  have hp := sigma_le_add_three_prime hn (by omega)
  exact ⟨rfl, hp, (prime_gap_two_iff hp).mp h⟩

lemma triperfect_no_far_collision {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hs : sigma 1 (n + d) = 3 * (n + d)) : antisigma n ≠ antisigma (n + d) := by
  intro h
  by_cases hn₅ : 5 ≤ n
  · have hc := low_abundance_far_collision hn₅ hd h hs.le
    omega
  · have hm := equal_input_le_double hn h
    have hc := small_collisions n (n+d) (by omega) (by omega) hn (by omega) (by omega) h
    rcases hc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega

end OMA.A225775
