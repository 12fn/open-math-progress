import Scratch

namespace FourPositiveCubes

theorem quadratic_terms (b t : ℕ) (hb : 0 < b)
    (ht : 12*b*t+t^2 < 6*b^2) : IsTerm (t^2+36*b*t+294*b^2) := by
  refine ⟨t^2+12*b*t+6*b^2, t^2+36*b*t+282*b^2,
    6*b^2-(12*b*t+t^2), 144*b^2+12*b*t,
    by positivity, by positivity, by omega, by positivity, ?_⟩
  zify
  rw [Nat.cast_sub (by omega : 12*b*t+t^2 ≤ 6*b^2)]
  push_cast
  ring

end FourPositiveCubes
