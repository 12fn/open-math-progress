import CircLeastBlock4
namespace FourSquareRefinement.ModLift
variable {p : ℕ} {x y z w t : ℤ} {r s : ZMod p}

def binary (r s x y : ZMod p) := 2*r*s*(x^2-y^2)+(1+2*(s^2-r^2))*x*y

structure Data (p : ℕ) (r s : ZMod p) (x y z w t : ℤ) : Prop where
  circle : r^2+s^2= -1
  first : (z:ZMod p)=r*x+s*y
  second : (w:ZMod p)=s*x-r*y
  root : (t:ZMod p)^2=binary r s x y
  front : 0 < x^2+y^2
  sign : 0≤x*y
  parity : 2 ∣ t^2-x*y

lemma norm_zero (h : Data p r s x y z w t) :
    (p:ℤ) ∣ x^2+y^2+z^2+w^2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h.first,h.second]
  linear_combination ((x:ZMod p)^2+(y:ZMod p)^2)*h.circle

lemma diff_zero (h : Data p r s x y z w t) :
    (p:ℤ) ∣ x*y+2*z*w-t^2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h.first,h.second,h.root,binary]
  ring

lemma bounds (hx : 0 < x^2+y^2) (hn : (p:ℤ)=x^2+y^2+z^2+w^2) :
    -(p:ℤ)<x*y+2*z*w ∧ x*y+2*z*w<p := by
  constructor <;> nlinarith [sq_nonneg (z+w),sq_nonneg (z-w),sq_nonneg (x+y),sq_nonneg (x-y)]

end FourSquareRefinement.ModLift
