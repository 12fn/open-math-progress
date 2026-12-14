import Scratch
namespace FourPositiveCubes

/-- A three-parameter homogeneous identity extending the norm-three family. -/
lemma cubic_target_identity (u v t : ℤ) :
    (u*t^2-9*u^3+12*v^3)^3 =
      (u*t^2-9*u^3-12*v^3)^3 +
      (u*t^2+12*u^2*t+27*u^3+12*v^3)^3 +
      (-u*t^2-12*u^2*t-27*u^3+12*v^3)^3 +
      (-12*u*v*t-36*u^2*v)^3 := by ring

lemma cubic_target_isTerm (u v t : ℤ)
    (hN : 0 ≤ u*t^2-9*u^3+12*v^3)
    (hW : 0 < u*t^2-9*u^3-12*v^3)
    (hX : 0 < u*t^2+12*u^2*t+27*u^3+12*v^3)
    (hY : 0 < -u*t^2-12*u^2*t-27*u^3+12*v^3)
    (hZ : 0 < -12*u*v*t-36*u^2*v) :
    IsTerm (u*t^2-9*u^3+12*v^3).toNat := by
  refine ⟨(u*t^2-9*u^3-12*v^3).toNat,
    (u*t^2+12*u^2*t+27*u^3+12*v^3).toNat,
    (-u*t^2-12*u^2*t-27*u^3+12*v^3).toNat,
    (-12*u*v*t-36*u^2*v).toNat,
    by omega, by omega,
    by omega, by omega, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simp only [Int.toNat_of_nonneg hN, Int.toNat_of_nonneg (le_of_lt hW),
    Int.toNat_of_nonneg (le_of_lt hX), Int.toNat_of_nonneg (le_of_lt hY),
    Int.toNat_of_nonneg (le_of_lt hZ)]
  exact cubic_target_identity u v t

end FourPositiveCubes
