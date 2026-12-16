import Check13
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem reduce_coordinates (hc : Short n c) :
    ∃ g a b : GaussianInt, g ≠ 0 ∧ a ≠ 0 ∧ IsCoprime a b ∧ c = g*a ∧ star c = g*b := by
  let g := EuclideanDomain.gcd c (star c)
  obtain ⟨a,ha⟩ := EuclideanDomain.gcd_dvd_left c (star c)
  obtain ⟨b,hb⟩ := EuclideanDomain.gcd_dvd_right c (star c)
  change c = g*a at ha
  change star c = g*b at hb
  have u : g ≠ 0 ∧ a ≠ 0 := mul_ne_zero_iff.mp (ha ▸ nonzero hc : g*a ≠ 0)
  refine ⟨g,a,b,u.1,u.2,?_,ha,hb⟩
  let x := EuclideanDomain.gcdA c (star c)
  let y := EuclideanDomain.gcdB c (star c)
  have e : g = c*x+star c*y := EuclideanDomain.gcd_eq_gcd_ab _ _
  rw [hb,ha] at e
  refine ⟨x,y,?_⟩
  apply mul_left_cancel₀ u.1
  calc
    g*(x*a+y*b) = g*a*x+g*b*y := by ring
    _ = g*1 := by rw [← e,mul_one]

theorem small_gcd {g : GaussianInt} (hc : Short n c) (ha : g ∣ c) (hb : g ∣ star c) :
    mag g ≤ 2 := by
  have he : star (J^n*c) - J^n*c = 2*I := by
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_star,
      Zsqrtd.im_star,hc.1] <;> norm_num [I]
  rw [star_mul,mul_comm (star c)] at he
  have hd : g ∣ 2*I := he ▸ dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)
  obtain ⟨z,hz⟩ := hd
  have h : mag g * mag z = 2 := by
    rw [← mag_mul,← hz]
    change ‖ι _‖ = _
    rw [map_mul,map_ofNat,map_I,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one]
  have hnz : z ≠ 0 := by
    rintro rfl
    simp [mag] at h
  exact (le_mul_of_one_le_right (by unfold mag; positivity) (mag_lb hnz)).trans_eq h

end
end OMA.A274721.Interpolation.SmallPoly
