import Hlinear
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def price (X : ℕ) (A : ℝ) (l : ℕ) :=
  Real.log l * (mass (apPrimes X l) + A / ((l-1:ℕ):ℝ)^2)

lemma price_pos {A : ℝ} (ha : 0 ≤ A) (X l : ℕ) : 0 ≤ price X A l :=
  mul_nonneg (log_nat_nonneg _) (add_nonneg (mass_nonneg _) (by positivity))

lemma meanGcd_le {X n : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) (hn : 0 < n) :
    meanGcd X n ≤ ∑ l ∈ n.primeFactors, price X A l := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [meanGcd]
  | prime_pow l a hl h0 =>
    rw [meanGcd_pow hl,Nat.primeFactors_prime_pow h0.ne' hl,sum_singleton]
    exact mul_le_mul_of_nonneg_left (ap_power_sum ha hl h a) (log_nat_nonneg _)
  | coprime a b ha hb hc ia ib =>
    rw [meanGcd_mul (by omega) (by omega) hc,Nat.primeFactors_mul (by omega) (by omega),
      sum_union hc.disjoint_primeFactors]
    exact add_le_add (ia (by omega)) (ib (by omega))

lemma price_power {l : ℕ} {A : ℝ} (ha : 0 ≤ A) (hl : l.Prime) (X : ℕ) :
    price X A l ≤ Real.log l * mass (apPrimes X l) + 2 * A * (1 / (l:ℝ)) := by
  have h2 : (2:ℝ) ≤ l := by exact_mod_cast hl.two_le
  have h1 : 0 < (l:ℝ)-1 := by linarith
  have h0 : 0 < (l:ℝ) := by linarith
  rw [price,mul_add,Nat.cast_sub hl.one_lt.le,Nat.cast_one]
  apply add_le_add_right
  have hh : Real.log l / ((l:ℝ)-1)^2 ≤ 2 / l := by
    field_simp
    nlinarith [Real.log_le_sub_one_of_pos h0]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh ha]

lemma price_rough {X l : ℕ} {A : ℝ} (ha : 0 ≤ A) (hl : l.Prime)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    price X A l ≤ A * logShare l + 2 * A * (1 / (l:ℝ)) := by
  have hh := h l hl.pos (Nat.coprime_one_right _)
  rw [Nat.totient_prime hl] at hh
  refine (price_power ha hl X).trans ?_
  unfold logShare
  apply add_le_add_left
  rw [← mul_div_assoc,mul_comm A (Real.log l),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (log_nat_nonneg l)

lemma price_far {X l : ℕ} {A : ℝ} (ha : 0 ≤ A) (hl : l.Prime)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    price X A l ≤ 20 * A * (tilt (1/10) l / l) := by
  have h0 : 0 < (l:ℝ) := Nat.cast_pos.mpr hl.pos
  have he : Real.log l + 3 ≤ 20 * tilt (1/10) l := by
    unfold tilt
    linarith [Real.add_one_le_exp (1/10 * Real.log l),log_nat_nonneg l]
  refine (price_rough ha hl h).trans ?_
  have hh := mul_le_mul_of_nonneg_left (share_error hl) ha
  have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he h0.le) ha
  simp only [div_eq_mul_inv] at hh hb ⊢
  linarith only [hh,hb]
#print axioms price_far

end OMA.A277312
