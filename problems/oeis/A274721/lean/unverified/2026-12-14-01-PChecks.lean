import Check12
namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

#check Nat.succ_div
#check Nat.div_add_mod
#check Nat.succ_div_of_dvd
#check Nat.div_eq_of_lt
#check ArithmeticFunction.vonMangoldt_sum
#check ArithmeticFunction.vonMangoldt_nonneg
#check Chebyshev.psi
#check Chebyshev.psi_zero
#check Nat.divisors
#check Nat.mem_divisors
#check Nat.div_div_eq_div_mul
#check Nat.div_div_self
#check Nat.div_div_comm
#check Real.log_two_gt_d9
#check Real.log_two_lt_d9
#check Real.log_le_sub_one_of_pos
#check Finset.sum_Ioc_succ_top
#check Finset.sum_filter
#check Nat.cast_div_le

end
end OMA.A274721.Gap.Primes
