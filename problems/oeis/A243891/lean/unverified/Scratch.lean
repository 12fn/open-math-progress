import Mathlib
namespace OMA.S_oeis_a243891
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 62 * n + 29
end OMA.S_oeis_a243891
open OMA.S_oeis_a243891
#eval (List.range 10).map f
#check Nat.Prime.of_mersenne
#check Nat.Prime.not_dvd_one
#check Nat.not_prime_of_dvd_of_lt
#check Nat.Prime.eq_one_or_self_of_dvd
#check Nat.gcd_pow_sub_one
#check Nat.pow_sub_one_gcd_pow_sub_one
#check Nat.coprime_pow_sub_one
#check orderOf_dvd_of_pow_eq_one
#check ZMod.orderOf_units_dvd_card_sub_one
