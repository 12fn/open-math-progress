import R3g
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

def D : ℝ := C + 1

theorem D_ge : 31 ≤ D := by unfold D; linarith [C_ge]

theorem A_diff (N : ℕ) {u v : ℝ} (huv : u ≤ v) :
    A N v - A N u ≤ (v-u)*G N v := by
  rw [A,A,G_eq,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun s hs => ?_
  rw [mul_left_comm (v-u),← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (mpos hs).le
  unfold ramp cut
  split
  next h =>
    rw [max_eq_left (by linarith),mul_one]
    linarith [le_max_left (u-height s) 0]
  next h => rw [max_eq_right (by linarith),max_eq_right (by linarith)]; simp

theorem A_step {N : ℕ} (hn : 0 < N) {u v : ℝ} (hu : D < u)
    (huv : u ≤ v) (hv : v ≤ u+1) :
    A N v * (u-D)^2 ≤ A N u * (v-D)^2 := by
  have he : 2*(v-D)^2 ≤ (v-C)*(v+u-2*D) := by
    rw [D] at *
    nlinarith [mul_nonneg (by linarith : 0 ≤ u+1-v) (by linarith : 0 ≤ v-C)]
  have hg : 0 ≤ G N v := zero_le_one.trans (G_ge (by linarith [D_ge]) N)
  have hh := mul_le_mul_of_nonneg_right he hg
  have hi := mul_le_mul_of_nonneg_right (G_upper hn v) (show 0 ≤ v+u-2*D by linarith)
  have hk : G N v * (v-D)^2 ≤ A N v * (v+u-2*D) := by linarith only [hh,hi]
  have hj := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr huv)
  have hl := mul_le_mul_of_nonneg_right (A_diff N huv) (sq_nonneg (v-D))
  linarith only [hj,hl]


theorem A_ratio_aux {N : ℕ} (hn : 0 < N) {u : ℝ} (hu : D < u)
    (k : ℕ) {v : ℝ} (huv : u ≤ v) (hv : v ≤ u + k) :
    A N v / (v-D)^2 ≤ A N u / (u-D)^2 := by
  induction k generalizing v with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hv
    rw [le_antisymm hv huv]
  | succ k ih =>
    push_cast at hv
    have hm : u ≤ max u (v-1) := le_max_left ..
    apply le_trans _ (ih hm (max_le (by simp) (by linarith)))
    exact (div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)).mpr
      (A_step hn (hu.trans_le hm) (max_le huv (by linarith))
        (by linarith [le_max_right u (v-1)]))

theorem A_quad {N : ℕ} (hn : 0 < N) (hz : 0 < Real.log N) {u : ℝ}
    (hu : D < u) (hu' : u ≤ 2*Real.log N + D) :
    B N * (u-D)^2 ≤ 4*Real.log N * A N u := by
  let v := 2*Real.log N + D
  have hv : D < v := by unfold v; linarith
  have he := (div_le_div_iff₀ (pow_pos (sub_pos.mpr hv) 2) (pow_pos (sub_pos.mpr hu) 2)).mp
    (A_ratio_aux hn hu ⌈v-u⌉₊ hu' (by linarith [Nat.le_ceil (v-u)]))
  have ha : B N * Real.log N ≤ A N v := by
    apply le_trans _ (A_lower hn v)
    exact mul_le_mul_of_nonneg_left (by unfold v; linarith [D_ge]) (zero_le_one.trans (B_ge _))
  apply le_of_mul_le_mul_left _ hz
  have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (u-D))
  unfold v at *
  linarith only [he,hb]

theorem A_zero {u : ℝ} (hu : u ≤ 0) (N : ℕ) : A N u = 0 := by
  refine sum_eq_zero fun s hs => ?_
  rw [ramp,max_eq_right (sub_nonpos.mpr (hu.trans (hpos hs))),mul_zero]

theorem A_z {N : ℕ} (hn : 0 < N) :
    2*A N (Real.log N) ≤ (Real.log N+C)*G N (Real.log N) := by
  simpa only [sub_self,A_zero le_rfl,sub_zero] using G_lower hn (Real.log N)


theorem A_convex (N : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v * A N u ≤ u * A N v := by
  rw [A,A,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_left_comm v,mul_left_comm u]
  apply mul_le_mul_of_nonneg_left _ (mpos hs).le
  by_cases h : height s ≤ u
  · rw [ramp,ramp,max_eq_left (by linarith),max_eq_left (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right huv (hpos hs)]
  · rw [ramp,max_eq_right (by linarith),mul_zero]
    exact mul_nonneg hu (le_max_right ..)

theorem G_mid {N : ℕ} (hn : 0 < N) (hz : 100000 * D ≤ Real.log N)
    {u : ℝ} (hu : Real.log N ≤ u) (hu' : u ≤ 2 * Real.log N) :
    2*A N u ≤ (u+C + 0.501 * (u-Real.log N)) * G N u := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have he : A N (Real.log N) ≤ 0.501 * Real.log N * G N u := by
    have ht := mul_le_mul (show Real.log N + C ≤ 2*(0.501*Real.log N) by
        unfold D at hz; linarith [C_ge]) (G_mono N hu)
        (zero_le_one.trans (G_ge hp.le N)) (by positivity)
    linarith only [ht,A_z hn]
  have hm : A N (u-Real.log N) ≤ 0.501 * (u-Real.log N) * G N u := by
    apply le_of_mul_le_mul_left _ hp
    apply le_trans (A_convex N (sub_nonneg.mpr hu) (by linarith))
    exact le_trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)) (by apply le_of_eq; ring)
  linarith only [G_lower hn u,hm]


theorem G_small {N : ℕ} (hn : 0 < N) (hz : 100000 * D ≤ Real.log N)
    {u : ℝ} (hu : Real.log N ≤ 100*u) (hu' : u ≤ 2 * Real.log N) :
    u * B N ≤ 2.52 * Real.log N * G N u := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have hg : 0 ≤ G N u := zero_le_one.trans (G_ge (by linarith) N)
  have hdu : D < u := by linarith [D_ge]
  have he : 2*A N u ≤ 1.252*u*G N u := by
    rcases le_total u (Real.log N) with hv|hv
    · have h := G_lower hn u
      rw [A_zero (sub_nonpos.mpr hv),sub_zero] at h
      apply h.trans
      exact mul_le_mul_of_nonneg_right (by unfold D at *; linarith [C_ge]) hg
    · apply (G_mid hn hz hv hu').trans
      exact mul_le_mul_of_nonneg_right (by unfold D at *; linarith [C_ge]) hg
  have hq := A_quad hn hp hdu (show u ≤ 2*Real.log N+D by linarith [D_ge])
  have hl : (0.999*u)^2 ≤ (u-D)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hb := mul_le_mul_of_nonneg_left hl (zero_le_one.trans (B_ge N))
  have ht := mul_le_mul_of_nonneg_left he hp.le
  apply le_of_mul_le_mul_left _ (by linarith : 0 < u)
  linarith only [hb,ht,hq,show 0 ≤ u*Real.log N*G N u from
    mul_nonneg (mul_nonneg (by linarith) hp.le) hg]


theorem G_large {N : ℕ} (hn : 0 < N) (hz : 100000 * D ≤ Real.log N)
    {u : ℝ} (hu : 2*Real.log N ≤ u) :
    B N ≤ 1.26 * G N u := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have hg : 0 ≤ G N u := zero_le_one.trans (G_ge (by linarith) N)
  have h₁ := mul_le_mul_of_nonneg_left (G_mono N (by linarith : Real.log N ≤ u))
    (show 0 ≤ Real.log N+C by linarith [C_ge])
  have h₂ := A_diff N (show Real.log N ≤ u-Real.log N by linarith)
  have h₃ := mul_le_mul_of_nonneg_left (G_mono N (by linarith : u-Real.log N ≤ u))
    (show 0 ≤ u-Real.log N-Real.log N by linarith)
  have h : 2* (u-Real.log N-27)*B N ≤ (2*u-1.5*Real.log N+1.5*C)*G N u := by
    linarith only [h₁,h₂,h₃,A_lower hn u,G_lower hn u,A_z hn]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(u-Real.log N-27) by linarith [D_ge])
  apply h.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold D at hz; linarith [C_ge]) hg

theorem G_bound {N : ℕ} (hn : 0 < N) (hz : 100000 * D ≤ Real.log N)
    {u : ℝ} (hu : Real.log N ≤ 100*u) :
    u * B N ≤ 1.26 * max (2*Real.log N) u * G N u := by
  rcases le_total u (2*Real.log N) with h|h
  · rw [max_eq_left h]
    linarith only [G_small hn hz hu h]
  · rw [max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left (G_large hn hz h)
      (by linarith [D_ge] : 0 ≤ u)]

end
end SplitSieve

end A262954
