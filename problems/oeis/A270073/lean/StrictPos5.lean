import SatUnique5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma strict_pos {x y m B : ℤ} (a c : ℤ) (hx : 0<x) (hy : 0<y) (hm : 0 < m)
    (hb : 0≤B) :
    ∃ t u : ℤ, m ∣ t-c ∧ m ∣ u-a ∧ y*t^2<x*u^2 ∧ B*|y*t^2-x*u^2|<t^2 := by
  obtain ⟨t,ht,hd⟩ := large c m (x*m+B*(x*m*(2*y+1))) hm
  have hm' : m≤x*m := by nlinarith
  have htm : x*m≤t := by linarith [show 0≤B*(x*m*(2*y+1)) by positivity]
  have hp : 0<t := by omega
  obtain ⟨u,he,hu,h₁,h₂⟩ := round_sqrt a hx hy hm htm
  have hu' : u≤y*t := by
    have hu₂ : u^2≤y*t^2 := by nlinarith [mul_nonneg (show 0≤x-1 by omega) (sq_nonneg u)]
    have : u^2≤(y*t)^2 := by
      nlinarith [mul_nonneg (show 0≤y^2-y by nlinarith) (sq_nonneg t)]
    nlinarith [show 0<y*t by positivity]
  refine ⟨t,u+m,hd,?_,h₂,?_⟩
  · rw [show u+m-a=u-a+m by ring];exact dvd_add he (dvd_refl _)
  rw [abs_of_neg (sub_neg.mpr h₂)]
  calc B* -(y*t^2-x*(u+m)^2)
    _ ≤ B*(x*m*(2*u+m)) := mul_le_mul_of_nonneg_left (by linarith) hb
    _ ≤ B*(x*m*((2*y+1)*t)) := by gcongr;linarith
    _ = B*(x*m*(2*y+1))*t := by ring
    _ < t^2 := by rw [sq];gcongr;linarith [show 0<x*m by positivity]

end FourSquareRefinement.Avoid
