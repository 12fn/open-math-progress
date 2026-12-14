
namespace ModThreeSpread

theorem seven_rep_bound {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : Balanced (49*n) := by
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have finish (a b c : ℤ) (hn : a^2+b^2+c^2=49*n)
      (hw : 2*span a b c ≤ 9*x+3*y) : Balanced (49*n) := by
    refine ⟨a,b,c,hn,?_⟩
    have hs := span_nonneg a b c
    have hp : 0 ≤ (9*x+3*y-2*span a b c)*(9*x+3*y+2*span a b c) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (x-3*y),sq_nonneg x,sq_nonneg y,sq_nonneg z]
  by_cases h : x ≤ 2*z
  · apply finish (-2*x+6*y+3*z) (6*x+3*y-2*z) (3*x-2*y+6*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonneg (show 0 ≤ -2*x+6*y+3*z by omega),
        abs_of_nonneg (show 0 ≤ 6*x+3*y-2*z by omega),
        abs_of_nonneg (show 0 ≤ 3*x-2*y+6*z by omega)]
      omega
  by_cases h' : 4*y ≤ x
  · apply finish (6*x-2*y-3*z) (-2*x+3*y-6*z) (3*x+6*y+2*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonneg (show 0 ≤ 6*x-2*y-3*z by omega),
        abs_of_nonpos (show -2*x+3*y-6*z ≤ 0 by omega),
        abs_of_nonneg (show 0 ≤ 3*x+6*y+2*z by omega)]
      omega
  · apply finish (-2*x-6*y+3*z) (6*x-3*y-2*z) (3*x+2*y+6*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonpos (show -2*x-6*y+3*z ≤ 0 by omega),
        abs_of_nonneg (show 0 ≤ 6*x-3*y-2*z by omega),
        abs_of_nonneg (show 0 ≤ 3*x+2*y+6*z by omega)]
      omega

end ModThreeSpread
