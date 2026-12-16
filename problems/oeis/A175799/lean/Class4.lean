import Box4

namespace PiPrefix
open Polynomial OMA.S_oeis_a175799

theorem normalizedReverse_inverse_root {H : ℤ[X]} (hc : H.coeff 0 ≠ 0) {z : ℂ}
    (hz : (H.map (Int.castRingHom ℂ)).IsRoot z) :
    ((normalizedReverse H).map (Int.castRingHom ℂ)).IsRoot z⁻¹ := by
  let ι := Int.castRingHom ℂ
  have hz0 : z ≠ 0 := by
    rintro rfl
    change (H.map ι).eval 0 = 0 at hz
    rw [← coeff_zero_eq_eval_zero, coeff_map] at hz
    exact hc (Int.cast_eq_zero.mp hz)
  let _ := invertibleOfNonzero hz0
  have he := eval₂_reverse_eq_zero_iff ι z H
  rw [invOf_eq_inv] at he
  change ((C (H.coeff 0) * H.reverse).map ι).eval z⁻¹ = 0
  rw [Polynomial.map_mul, map_C, eval_mul, eval_C, eval_map]
  rw [he.mpr (by simpa only [IsRoot, eval_map] using hz), mul_zero]

theorem square_factor_root_unity_of_box {n : ℕ} (hn : 1 ≤ n) {H : ℤ[X]}
    (hd : H*H ∣ integerPrefix n) (hdeg : H.natDegree ≤ 5)
    (hbox : Coeffs.boxCheck H.natDegree (Coeffs.allowedOrLarge H.natDegree) (H.natDegree+1) [] = true)
    {z : ℂ} (hz : (H.map (Int.castRingHom ℂ)).IsRoot z) : z^120=1 := by
  have hc := square_factor_constant hd
  have h := Coeffs.good_of_box hbox (normalizedReverse H) (normalizedReverse_degree (by omega))
    (normalizedReverse_monic hc) (fun _ => square_factor_house hn hd)
    (fun _ hi => Coeffs.actual_choices hn hd hdeg hi) (normalizedReverse_inverse_root (by omega) hz)
  simpa using h

theorem degree_four_square_factor_roots {n : ℕ} (hn : 1 ≤ n) {H : ℤ[X]}
    (hd : H*H ∣ integerPrefix n) (hdeg : H.natDegree ≤ 4)
    {z : ℂ} (hz : (H.map (Int.castRingHom ℂ)).IsRoot z) : z^120=1 :=
  square_factor_root_unity_of_box hn hd (by omega) (Coeffs.box4 _ hdeg) hz

#print axioms degree_four_square_factor_roots
end PiPrefix
