import Check10
namespace OMA.A274721.Interpolation.Shifted
noncomputable section
open Polynomial PrimeFactor
variable {n l k D s r : ℕ}

def bound (s n : ℕ) (f : Col l ↪ Row k D) : ℝ :=
  (Real.sqrt 17 ^ (l-1))^(selected f).card *
    weight (minorPoly s f) (selected f).card n

theorem minor_upper (f : Col l ↪ Row k D) {c : GaussianInt} (h : (J^s*c).im = -1)
    (hn : ‖ι (J^s*c)‖ ≤ (5:ℝ)^n) :
    mag ((mat s l k D c).submatrix f id).det * (Real.sqrt 17 ^ s)^(selected f).card ≤
      bound s n f := by
  have ne : c ≠ 0 := by
    intro e
    have := h
    simp [e] at this
  have b := congrArg (fun z : ℂ => ‖z‖) (delta_identity s h)
  simp only [norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one] at b
  have hh := weight_bound (minor_deg s f) (norm_nonneg _) hn b
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq] at hh
  unfold mag
  change ‖ι _‖ * _ ≤ _
  rw [minor_scale s f ne,norm_mul,norm_pow,norm_mul,norm_pow,length_star,length_eq,bound]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  exact le_of_eq (by rw [mul_pow,mul_pow]; ring)



end
end OMA.A274721.Interpolation.Shifted
