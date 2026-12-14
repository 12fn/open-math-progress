import Mathlib

namespace SpreadDescent

theorem reflection_norm (x y z : ℤ) :
    (-x + 2*y + 2*z)^2 + (2*x - y + 2*z)^2 + (2*x + 2*y - z)^2 =
      9 * (x^2 + y^2 + z^2) := by ring

theorem reflection_integral (x y z : ℤ) (h : 3 ∣ x+y+z) :
    3 ∣ -x+2*y+2*z ∧ 3 ∣ 2*x-y+2*z ∧ 3 ∣ 2*x+2*y-z := by
  obtain ⟨k,hk⟩ := h
  refine ⟨⟨2*k-x, ?_⟩, ⟨2*k-y, ?_⟩, ⟨2*k-z, ?_⟩⟩ <;> omega

theorem reflection_rep (x y z : ℤ) (h : 3 ∣ x+y+z) :
    ((-x+2*y+2*z)/3)^2 + ((2*x-y+2*z)/3)^2 + ((2*x+2*y-z)/3)^2 =
      x^2+y^2+z^2 := by
  obtain ⟨hx,hy,hz⟩ := reflection_integral x y z h
  have ha := Int.ediv_mul_cancel hx
  have hb := Int.ediv_mul_cancel hy
  have hc := Int.ediv_mul_cancel hz
  have ha2 := congrArg (fun a : ℤ => a^2) ha
  have hb2 := congrArg (fun a : ℤ => a^2) hb
  have hc2 := congrArg (fun a : ℤ => a^2) hc
  nlinarith only [reflection_norm x y z, ha2, hb2, hc2]

end SpreadDescent
