import Check3
namespace OMA.A274721.NoThreshold
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near
theorem return_est : (1:ℝ) ≤ 65536*‖d‖ ∧ 44000*‖d‖ ≤ 1 := by
  have h := return_calc
  let z := J^1821 - star J^1821
  have h' : (17:ℝ)^1821 ≤ 65536^2*(z.norm:ℝ) ∧
      (44000:ℝ)^2*(z.norm:ℝ) ≤ 17^1821 := by
        have cast (x y : ℤ) (g : x ≤ 65536^2*y ∧ 44000^2*y ≤ x) :
            (x:ℝ) ≤ 65536^2*(y:ℝ) ∧ (44000:ℝ)^2*(y:ℝ) ≤ (x:ℝ) := by exact_mod_cast g
        simpa only [Int.cast_pow,Int.cast_ofNat] using cast (17^1821) z.norm h
  have e : z.norm = ‖d‖^2 * (17:ℝ)^1821 := by
    have e' : ι z = d * ι (star J)^1821 := by
      rw [show z = _ from rfl,map_sub,map_pow,map_pow,d,A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 1821,
      pow_mul,norm_pi]
  rw [e,← mul_assoc,← mul_assoc] at h'
  have p : (0:ℝ)<17^1821 := by positivity
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (le_mul_iff_one_le_left p).mp h'.1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (mul_le_iff_le_one_left p).mp h'.2

end
end OMA.A274721.NoThreshold
