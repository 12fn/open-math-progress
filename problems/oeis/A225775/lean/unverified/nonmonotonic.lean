import Mathlib
namespace OMA.S_oeis_a225775
def antisigma (n : ℕ) : ℕ := n * (n + 1) / 2 - ArithmeticFunction.sigma 1 n
end OMA.S_oeis_a225775
namespace OMA.A225775
open OMA.S_oeis_a225775 ArithmeticFunction
lemma sigma_prime_eval {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simp [sigma_one_apply, hp.sum_divisors]
lemma sigma_1678 : sigma 1 1678 = 2520 := by
  rw [show 1678 = 2 * 839 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 839),
    sigma_prime_eval Nat.prime_two, sigma_prime_eval (by norm_num : Nat.Prime 839)]
lemma sigma_1680 : sigma 1 1680 = 5952 := by
  rw [show 1680 = 16 * 105 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 105)]
  have h₁ : sigma 1 16 = 31 := by
    change sigma 1 (2 ^ 4) = 31
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  have h₂ : sigma 1 105 = 192 := by
    rw [show 105 = 3 * (5 * 7) by norm_num,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 (5*7)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 7),
      sigma_prime_eval (by norm_num : Nat.Prime 3),
      sigma_prime_eval (by norm_num : Nat.Prime 5),
      sigma_prime_eval (by norm_num : Nat.Prime 7)]
  norm_num [h₁,h₂]
lemma sigma_332637 : sigma 1 332637 = 443520 := by
  rw [show 332637 = 3 * 110879 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 110879),
    sigma_prime_eval (by norm_num : Nat.Prime 3),
    sigma_prime_eval (by norm_num : Nat.Prime 110879)]
lemma sigma_332640 : sigma 1 332640 = 1451520 := by
  rw [show 332640 = 32 * (27 * 385) by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 (27*385)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 385)]
  have h₁ : sigma 1 32 = 63 := by
    change sigma 1 (2 ^ 5) = 63
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  have h₂ : sigma 1 27 = 40 := by
    change sigma 1 (3 ^ 3) = 40
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have h₃ : sigma 1 385 = 576 := by
    rw [show 385 = 5 * (7 * 11) by norm_num,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 (7*11)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 11),
      sigma_prime_eval (by norm_num : Nat.Prime 5),
      sigma_prime_eval (by norm_num : Nat.Prime 7),
      sigma_prime_eval (by norm_num : Nat.Prime 11)]
  norm_num [h₁,h₂,h₃]
lemma nonmonotone_gap_two : antisigma 1680 < antisigma 1678 := by
  unfold antisigma
  rw [sigma_1680,sigma_1678]
  norm_num
lemma nonmonotone_gap_three : antisigma 332640 < antisigma 332637 := by
  unfold antisigma
  rw [sigma_332640,sigma_332637]
  norm_num
#print axioms nonmonotone_gap_two
#print axioms nonmonotone_gap_three
end OMA.A225775
