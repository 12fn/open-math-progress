import Norm
open scoped NumberTheorySymbols
#check jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
#check jacobiSym.mod_right
#check jacobiSym.mul_right'
#check ZMod.nonsquare_of_jacobiSym_eq_neg_one
#check ZMod.sq_eq_one_iff
#check ZMod.natCast_zmod_val
#check Nat.sq_mul_squarefree
#check Squarefree.coprime_of_mul
#check Squarefree.of_mul_right
#check Nat.squarefree_mul_iff
#check Nat.coprime_div_gcd_div_gcd
#check Nat.Coprime.mul_dvd_of_dvd_of_dvd
#check Nat.modEq_zero_iff_dvd
#check Nat.ModEq.pow
#check Nat.coprime_iff_gcd_eq_one
#check Nat.ModEq.of_mul_left
#check Finset.induction_on
#check Nat.Prime.coprime_iff_not_dvd
#check ZMod.natCast_eq_zero_iff
#check Nat.ModEq.mul_left'
#check Nat.ModEq.of_dvd
example : J(-5 | 2)=1 := by norm_num
example : J(-5 | 3)=1 := by norm_num
example : J(-5 | 5)=0 := by norm_num
