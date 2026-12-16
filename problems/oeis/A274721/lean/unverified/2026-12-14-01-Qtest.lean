import Check13
open Polynomial
#synth NormalizedGCDMonoid GaussianInt
#synth GCDMonoid GaussianInt
#check IsFractionRing.lift
#check IsFractionRing.lift_algebraMap
#check Polynomial.map_dvd_map'
#check Polynomial.IsPrimitive.mul
#check Polynomial.isPrimitive_one
#check Polynomial.isPrimitive_pow
#check Polynomial.isPrimitive_primPart
#check Polynomial.eq_C_content_mul_primPart
#check Polynomial.C_dvd_iff_dvd_coeff
#check Polynomial.leadingCoeff_C_mul_X_sub_C
#check Polynomial.natDegree_C_mul_X_sub_C
#check GCDMonoid.ofGCD
#check EuclideanDomain.gcd_dvd_left
#check EuclideanDomain.gcd_eq_gcd_ab
#check exists_gcd_eq_mul
#check exists_coprime
#check IsCoprime.isUnit_of_dvd'
#check EuclideanDomain.gcd
#check Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map
