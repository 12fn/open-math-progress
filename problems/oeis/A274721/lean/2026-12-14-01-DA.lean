import Extra
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Near in
theorem angle : ‖(1-Rotation.A₀)/2‖ ≤ 73322/10000000 := by
  let z := (-I)*J^16 - star J^16
  have h : (10000000:ℤ)^2 * z.norm ≤ (2*73322)^2 * 17^16 := by decide +kernel
  have h' : (10000000:ℝ)^2*(z.norm:ℝ) ≤ (2*73322)^2 * 17^16 := by exact_mod_cast h
  have e : z.norm = ‖Rotation.A₀-1‖^2 * (17:ℝ)^16 := by
    have e' : ι z = (Rotation.A₀-1) * ι (star J)^16 := by
      rw [show z = _ from rfl,map_sub,map_mul,map_neg,map_I,map_pow,map_pow,Rotation.A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 16,
      pow_mul,norm_pi]
  rw [e,← mul_assoc] at h'
  rw [norm_div,Complex.norm_ofNat,norm_sub_rev]
  apply le_of_sq_le_sq _ (by positivity)
  linarith

def τ : ℝ := 281/250

theorem τ_pos : 0 < τ := by norm_num [τ]
theorem τ_ge : 1 ≤ τ := by norm_num [τ]
theorem ratio_ge : 1 ≤ 91/τ := by norm_num [τ]
theorem τ_ne : (τ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ_pos.ne'

theorem shear {a b : ℂ} (hu : ‖a‖^2+‖b‖^2 = 1) (hb : ‖b‖ ≤ 73322/10000000) :
    ‖a/(τ:ℂ)‖^2 + ‖b/91‖^2 < 1 ∧
    ‖91*b‖^2 + ‖(τ:ℂ)*a‖^2 + (‖a/(τ:ℂ)‖^2 + ‖b/91‖^2) ≤ 5/2 := by
  have h : ‖b‖^2 ≤ (73322/10000000:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simp only [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    τ]
  constructor <;> nlinarith [sq_nonneg ‖b‖]

theorem scaling (N i h : ℕ) (hi : i ≤ N) (a b : ℂ) :
    ((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N * (T N i a b).coeff h =
    (Rotation.block N i (91*b) (a/(τ:ℂ)) ((τ:ℂ)*a) (b/91)).coeff h *
      (91*(τ:ℂ))^h := by
  let g := Rotation.block N i (91*b) (a/(τ:ℂ)) ((τ:ℂ)*a) (b/91)
  have t : C (((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N) * T N i a b =
      g.comp (C (91*(τ:ℂ)) * X) := by
    have hs : ((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N = 91^i * (τ:ℂ)^(N-i) := by
      rw [div_pow]
      conv_lhs => arg 2; rw [← Nat.add_sub_of_le hi,pow_add]
      have := τ_ne
      field_simp
    rw [hs]
    simp only [g,Rotation.block,T,mul_comp,pow_comp,lin,add_comp,mul_comp,C_comp,X_comp]
    have h1 : C (a/(τ:ℂ)) * (C (91*(τ:ℂ)) * X) = C ((91:ℂ)*a) * X := by
      rw [← mul_assoc,← map_mul]
      have := τ_ne
      congr 2
      field_simp
    have h2 : C (b/91) * (C (91*(τ:ℂ)) * X) = C ((τ:ℂ)*b) * X := by
      rw [← mul_assoc,← map_mul]
      congr 2
      ring
    rw [h1,h2]
    simp only [map_mul,map_pow]
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow]
    congr 2 <;> ring
  have e := congrArg (fun p : ℂ[X] => p.coeff h) t
  rw [coeff_C_mul] at e
  exact e.trans (comp_coeff _ _ _)

end
end OMA.A274721.Tilt
