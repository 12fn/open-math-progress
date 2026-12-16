import Check13
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem primitive_linear (hab : IsCoprime a b) :
    (C a * X - C b).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro g hg
  rw [C_dvd_iff_dvd_coeff] at hg
  apply hab.isUnit_of_dvd'
  · simpa [coeff_C_mul_X] using hg 1
  · simpa [coeff_C_mul_X] using hg 0

theorem integral_descent {Q : GaussianInt[X]} (hq : Q.IsPrimitive)
    (hd : Q.map ι ∣ P.map ι) : Q ∣ P := by
  let K := FractionRing GaussianInt
  let f : K →+* ℂ := IsFractionRing.lift (show Function.Injective ι from
    GaussianInt.toComplex_injective)
  have he : f.comp (algebraMap GaussianInt K) = ι := by
    apply RingHom.ext
    intro x
    exact IsFractionRing.lift_algebraMap (K := K) (show Function.Injective ι from
      GaussianInt.toComplex_injective) x
  apply hq.dvd_of_fraction_map_dvd_fraction_map (K := K)
  rwa [← Polynomial.map_dvd_map' f,Polynomial.map_map,Polynomial.map_map,he]

theorem linear_power (ha : a ≠ 0) (hab : IsCoprime a b)
    (hd : (X - C (ι b / ι a))^m ∣ P.map ι) :
    (C a * X - C b)^m ∣ P := by
  have hne := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr ha
  have hp (u : ℕ) : ((C a * X - C b)^u).IsPrimitive := by
    let _ : NormalizedGCDMonoid GaussianInt := Classical.choice inferInstance
    induction u with
    | zero => rw [pow_zero]; exact isPrimitive_one
    | succ u ih => rw [pow_succ]; exact ih.mul (primitive_linear hab)
  apply integral_descent (hp m)
  rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,map_C,
    show C (ι a)*X-C (ι b) = C (ι a)*(X-C (ι b / ι a)) by
      rw [mul_sub,← C_mul,mul_div_cancel₀ _ hne],mul_pow]
  have hu : IsUnit (C (ι a) ^ m) := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)).pow _
  simpa only [one_mul] using mul_dvd_mul (show C (ι a)^m ∣ 1 from hu.dvd) hd

end
end OMA.A274721.Interpolation.SmallPoly
