import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Hosts
/- M = ρ N, c = √K, W = K^4. Only algebra is needed for the estimates
in §4.3. Even c = 16 is enough for this part. -/

theorem threshold {M c K D : ℝ} (big : 16 ≤ c) (sq : c*c = K)
    (used : 1 < c*M) (defD : D = M*K/16) :
    1 < D ∧
    2*K*D + K^3*(D + c*M) < M*K^4/2 ∧
    M ≤ D := by
  have hc : 0 < c := by linarith
  have hk : 256 ≤ K := by nlinarith
  have hpos : 0 < K := by linarith
  have hm : 0 < M := pos_of_mul_pos_right (by linarith : 0 < c*M) hc.le
  have high : 16 < M*K := by
    calc
      _ ≤ c := big
      _ < c*(c*M) := by nlinarith
      _ = M*K := by rw [← sq]; ring
  have cover : c*M ≤ D := by
    have h : 16*c ≤ K := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h hm.le]
  have hd : 1 < D := by linarith
  refine ⟨hd, ?_, by nlinarith⟩
  have hpower : K ≤ K^3 := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ K^2 by nlinarith) hpos.le]
  calc
    _ ≤ 2*K^3*D + K^3*(D + D) := by
      have k3 : 0 ≤ K^3 := (pow_pos hpos 3).le
      nlinarith [mul_le_mul_of_nonneg_right hpower (show 0 ≤ D by linarith),
        mul_le_mul_of_nonneg_left cover k3]
    _ = M*K^4/4 := by rw [defD]; ring
    _ < M*K^4/2 := by linarith [mul_pos hm (pow_pos hpos 4)]

#print axioms Hosts.threshold
end Hosts
