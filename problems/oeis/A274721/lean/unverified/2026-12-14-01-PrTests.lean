import Check7
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

#check add_pow_prime_eq
#check Polynomial.modByMonicHom
#check Polynomial.modByMonic_add
#check Polynomial.add_modByMonic
#check Polynomial.smul_modByMonic
#check Polynomial.modByMonic_C_mul
#check Polynomial.C_mul_modByMonic
#check Polynomial.modByMonicHom_apply
#check Polynomial.coeff_X_add_C_pow
#check Nat.choose_modEq_choose_mod
#check Nat.ModEq.choose
#check Nat.Prime.choose_modEq_choose_mod
#check Nat.Prime.dvd_choose_self
#check Matrix.detRowAlternating
#check Matrix.detRowAlternating_apply
#check AlternatingMap.map_eq_zero_of_eq
#check Finset.card_le_card_of_injOn
#check Finset.card_filter_add_card_filter_not
#check Finset.dvd_prod_of_mem
#check Finset.prod_dvd_prod_of_subset
#check Fintype.sum_option
#check Fin.sum_univ_three
#check Finset.card_image_le
#check Finset.prod_dvd_of_coprime
#check IsCoprime.mul_dvd

end
end OMA.A274721.Interpolation.PrimeFactor
