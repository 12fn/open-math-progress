import OddGap
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fac_pair (k : ℕ) : 2^k*k.factorial ≤ (k+1)^k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow, pow_right_comm 2, pow_right_comm (k+1),sq k.factorial,
    Nat.factorial_eq_prod_range_add_one, ← prod_range_reflect (fun i => i+1) k]
  conv_lhs => arg 2;arg 1;rw [prod_range_reflect (fun i => i+1) k]
  rw [← prod_mul_distrib, ← card_range k, ← prod_const, ← prod_const]
  simp only [card_range]
  rw [← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  have hi' := mem_range.mp hi
  rw [show k-1-i+1=k-i by omega]
  have hh : i+(k-i)=k := by omega
  generalize k-i=z at hh ⊢
  nlinarith [sq_nonneg ((i:ℤ)+1-↑z)]

lemma fac_exp (k : ℕ) : (25*k)^k ≤ 68^k*k.factorial := by
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k
  rw [← mul_one (k:ℝ)] at h
  rw [Real.exp_nat_mul,mul_one] at h
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < ↑k.factorial)).mp h
  have ht : (25*(k:ℝ))^k ≤ 68^k*(k.factorial:ℝ) := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 25^k)).trans
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.exp_one_lt_d9] : 25*Real.exp 1 ≤ 68) k) (by positivity)
  exact_mod_cast ht

lemma bin_lower_nat {n k a b : ℕ} (h : (k+1)*a ≤ 2*b*(n+1-k)) :
    a^k ≤ b^k*n.choose k := by
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (k+1)^k)).mp
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left h k).trans
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)).trans
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  convert! Nat.mul_le_mul_right (b^k*n.choose k) (fac_pair k) using 1
  ring

lemma bin_upper_nat {n k a b : ℕ} (hk : 0 < k) (h : 68*n*b ≤ 25*k*a) :
    b^k*n.choose k ≤ a^k := by
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (25*k)^k)).mp
  apply (Nat.mul_le_mul_right _ (fac_exp k)).trans
  rw [show 68^k*k.factorial*(b^k*n.choose k) = 68^k*b^k*(k.factorial*n.choose k) by ring,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  apply (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n k)).trans
  rw [← mul_pow,← mul_pow,← mul_pow,mul_right_comm 68 b]
  exact Nat.pow_le_pow_left h k
