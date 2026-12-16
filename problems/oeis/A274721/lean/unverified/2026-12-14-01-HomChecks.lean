import SmallPolyA
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

#check Polynomial.eval_finsetSum
#check Polynomial.coeff_sum
#check Polynomial.funext
#check Polynomial.eq_of_infinite_eval_eq
#check Polynomial.eq_of_infinite_isRoot
#check Polynomial.natDegree_taylor
#check Polynomial.map_sum
#check Polynomial.map_pow
#check Polynomial.coeff_mul_X_pow
#check Polynomial.coeff_X_pow_mul
#check Polynomial.coeff_X_pow_mul'
#check Polynomial.coeff_X_add_C_pow
#check Polynomial.coeff_X_add_C_pow'
#check Polynomial.coeff_C_mul
#check Polynomial.comp_C_mul_X_coeff
#check Polynomial.coeff_comp_X_mul
#check Polynomial.coeff_comp_C_mul_X
#check Polynomial.coeff_comp_X_add_C
#check Polynomial.natDegree_map_le
#check Polynomial.mapRingHom
#check Polynomial.C_pow
#check Polynomial.coeff_zero_eq_eval_zero
#check Polynomial.dvd_iff_isRoot
#check Polynomial.coeff_mul_X_pow'
#check Polynomial.taylor_eval

end
end OMA.A274721.Interpolation.SmallPoly
