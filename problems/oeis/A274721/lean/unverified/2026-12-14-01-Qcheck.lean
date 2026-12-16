import Check13
open Polynomial
#synth IsGCDMonoid GaussianInt
#synth Nonempty (NormalizedGCDMonoid GaussianInt)
#check leadingCoeff_sub_of_degree_lt
#check leadingCoeff_C_mul
#check degree_C_le
#check degree_C_mul_X
#check natDegree_C_mul_X
#check Polynomial.coeff_mul
#check Polynomial.coeff_sub
#check Polynomial.coeff_C_mul
#check Polynomial.map_map
#check Polynomial.natDegree_add_C
#check Polynomial.natDegree_sub_C
#check Polynomial.coeff_C_mul_X
#check dvd_mul_left
