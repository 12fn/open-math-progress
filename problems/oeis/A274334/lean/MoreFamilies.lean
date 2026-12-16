import Scratch

namespace FourPositiveCubes

theorem identity_7_5 (u v : ℤ) :
    (7*u^2+5*v^2)^3=(5*u^2+7*v^2)^3+(u^2+12*u*v-v^2)^3+
      (u^2-12*u*v-v^2)^3+(6*u^2-6*v^2)^3 := by ring

theorem identity_25_7 (u v : ℤ) :
    (25*u^2+7*v^2)^3=(7*u^2+25*v^2)^3+(9*u^2+32*u*v-9*v^2)^3+
      (9*u^2-32*u*v-9*v^2)^3+(24*u^2-24*v^2)^3 := by ring

theorem identity_49_47 (u v : ℤ) :
    (49*u^2+47*v^2)^3=(24*u^2-24*v^2)^3+(u^2+96*u*v-v^2)^3+
      (u^2-96*u*v-v^2)^3+(47*u^2+49*v^2)^3 := by ring

theorem positive_family_7_5 (b s : ℕ) (hb : 0<b) :
    IsTerm (7*s^2+182*b*s+1188*b^2) := by
  refine ⟨5*s^2+130*b*s+852*b^2, s^2+38*b*s+324*b^2,
    s^2+14*b*s+12*b^2, 6*s^2+156*b*s+1008*b^2,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

theorem positive_family_25_7 (b s : ℕ) (hb : 0<b) :
    IsTerm (25*s^2+200*b*s+407*b^2) := by
  refine ⟨7*s^2+56*b*s+137*b^2, 9*s^2+104*b*s+263*b^2,
    9*s^2+40*b*s+7*b^2, 24*s^2+192*b*s+360*b^2,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

theorem positive_family_49_47 (b s : ℕ) (hb : 0<b) :
    IsTerm (49*s^2+9506*b*s+461088*b^2) := by
  refine ⟨24*s^2+4656*b*s+225792*b^2, s^2+290*b*s+18720*b^2,
    s^2+98*b*s+96*b^2, 47*s^2+9118*b*s+442272*b^2,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

end FourPositiveCubes
