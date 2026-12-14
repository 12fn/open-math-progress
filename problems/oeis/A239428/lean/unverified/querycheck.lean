import Mathlib

/-!
# Prime counts in two summand intervals

Source: https://oeis.org/A239428 (Zhi-Wei Sun)
Credit: @pyaf
-/

namespace OMA.S_oeis_a239428

/-- Number of primes in the interval (k, 2k]. -/
def intervalCount (k : ℕ) : ℕ := Nat.primeCounting (2 * k) - Nat.primeCounting k

/-- A239428, indexed from 1. The smaller summand k determines its partner n-k. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n / 2)).filter fun k =>
    (intervalCount k).Prime ∧ (intervalCount (n - k)).Prime).card

end OMA.S_oeis_a239428
open Nat Filter Finset
#check Nat.recOnMul
#check Nat.recOnMulOfConst
#check Nat.recOnMulPrime
#check Nat.recOnPrimeCoprime
#check Nat.totient_mul_of_prime_of_not_dvd
#check Nat.totient_mul_of_prime_of_dvd
#check Nat.prod_divisorsAntidiagonal
#check Nat.sum_div_divisors
#check Nat.sum_divisorsAntidiagonal
#check Nat.sum_divisorsAntidiagonal'
#check Nat.sum_divisorsAntidiagonal_swap
#check Nat.sum_totient
#check tendsto_sum_range_one_div_nat_succ_atTop
#check Real.tendsto_sum_range_one_div_nat_succ_atTop
#check Nat.sum_divisors_swap
#check Nat.primeCounting_add_le
