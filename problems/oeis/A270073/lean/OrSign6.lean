import ResSpan6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v : Point} {n a b c K : ℤ}

lemma forced (hu : u.Q=0) (hv : v.Q=0) (ho : u.polar v=0)
    (pu : u.x*u.y<0) (pv : v.x*v.y<0) : 0< u.x*v.x*(u.dot v) := by
  have h₁ : 0< u.z*u.w := by unfold Q at hu; nlinarith
  have h₂ : 0< v.z*v.w := by unfold Q at hv; nlinarith
  have nz {x y : ℤ} (h : 0<x*y) : 0<x^2 := by
    exact sq_pos_of_ne_zero (left_ne_zero_of_mul h.ne')
  have h₃ := cone_comb hu hv ho v.z (-u.z)
  have h₄ := cone_comb hu hv ho v.w (-u.w)
  simp only [Q,comb] at h₃ h₄
  let r := u.x*v.y+u.y*v.x
  have hz : u.z*v.z*r<0 := by
    unfold r
    linear_combination -h₃ + mul_neg_of_pos_of_neg (nz h₂) pu +
      mul_neg_of_pos_of_neg (nz h₁) pv + sq_nonneg (v.z*u.t + -u.z*v.t)
  have hw : u.w*v.w*r<0 := by
    unfold r
    linear_combination -h₄ + mul_neg_of_pos_of_neg (nz (show 0< v.w*v.z by rw [mul_comm];exact h₂)) pu +
      mul_neg_of_pos_of_neg (nz (show 0< u.w*u.z by rw [mul_comm];exact h₁)) pv + sq_nonneg (v.w*u.t + -u.w*v.t)
  have hx : u.x*v.x*r<0 := by
    unfold r
    linear_combination mul_neg_of_pos_of_neg (nz (show 0< u.x*(-u.y) by simpa using pu)) pv +
      mul_neg_of_pos_of_neg (nz (show 0< v.x*(-v.y) by simpa using pv)) pu
  have pos {s : ℤ} (h : s*r<0) : 0< u.x*v.x*s := by
    apply pos_of_mul_pos_left (b:=r^2) _ (sq_nonneg r)
    linear_combination mul_pos_of_neg_of_neg hx h
  unfold Point.dot
  linear_combination pos hx + mul_pos_of_neg_of_neg pu pv + pos hz + pos hw

end FourSquareRefinement.Oriented
