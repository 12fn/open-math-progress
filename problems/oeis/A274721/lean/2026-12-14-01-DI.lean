import DG
import DH
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)
set_option maxHeartbeats 800000 in
theorem raw_lt (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    raw N K Q < 2^(17*(Q*Q)) := by
  let p := Q*Q
  have sp := spos
  have hb := bpos
  calc
    _ = ((17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
          ((N+2:ℝ)^(K+K) * (2*K).factorial) * 2^(K*(N+1-K)+72*N) *
          91^(22*Q*(22*Q)) * Real.sqrt 2^(22*Q*(22*Q+1))) /
          (2^(300*p)*(S^Q)^K) := by
      unfold raw cost p
      rw [div_pow,one_pow]
      ring
    _ < 2^(17*(Q*Q)) := by
      rw [div_lt_iff₀ (by positivity)]
      have a := mul_le_mul (anchor hq) (shift_cost hq hk) (by positivity) (by positivity)
      have b := mul_le_mul a (poly_cost hq hk hn) (by positivity) (by positivity)
      have c := mul_le_mul b (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (exp_grid hk hn))
        (by positivity) (by positivity)
      have g := mul_le_mul c (r_cost Q) (by positivity) (by positivity)
      refine lt_of_le_of_lt (mul_le_mul g (sqrt_grid Q) (by positivity) (by positivity)) ?_
      simp only [← pow_add]
      exact lt_of_eq_of_lt (by congr 1; ring) (margin hq hk)

theorem exponential {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) : B^(128*Q) < mag c := by
  have hk : 36*Q-72+72=36*Q := by omega
  have hn : 92*Q-1+1=92*Q := by omega
  by_contra! hc
  exact (raw_lt hq hk hn).not_ge (compare sc hq hk hn hc)


end
end OMA.A274721.Tilt
