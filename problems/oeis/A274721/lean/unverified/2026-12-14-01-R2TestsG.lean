import TestD
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

#check AddMonoidAlgebra.single
#check AddMonoidAlgebra.of
#check AddMonoidAlgebra.single_pow
#check AddMonoidAlgebra.single_apply
#check AddMonoidAlgebra.coeff_single
#check AddMonoidAlgebra.algebraMap_apply
#check AddMonoidAlgebra.single_mul_single
#check AddMonoidAlgebra.coeff_sum
#check AddMonoidAlgebra.coeff_one
#check sub_pow_char_pow
#check ZMod.natCast_self
#check eval₂_eq_sum_range
#check eval₂RingHom
#check ZMod.natCast_eq_natCast_iff
#check CharP.cast_eq_zero
#check AddMonoidAlgebra.liftNC

end
end OMA.A274721.Interpolation.SmallPoly
