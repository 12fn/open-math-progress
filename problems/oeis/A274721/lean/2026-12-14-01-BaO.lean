import BaN
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem exp1 (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    K*(N+1-K)+72*N ≤ 2017*(Q*Q) := by
  rw [show N+1-K=56*Q+72 by omega]
  have a := Nat.mul_le_mul (show K ≤ 36*Q by omega) (le_refl (56*Q+72))
  nlinarith

theorem exp2 (hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    9814*(Q*Q) < 300*(Q*Q) + 265*Q*K := by
  have a := congrArg (fun i => i*Q) hk
  nlinarith

set_option maxHeartbeats 800000 in
theorem raw_lt (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    raw N K Q < 1 := by
  let p := Q*Q
  have hb := bpos
  calc
    _ = ((17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
          ((N+2:ℝ)^(K+K) * (2*K).factorial) * 2^(K*(N+1-K)+72*N) *
          96^(22*Q*(22*Q)) * Real.sqrt 2^(22*Q*(22*Q+1))) /
          (2^(300*p)*2^(265*Q*K)) := by
      unfold raw cost p
      rw [div_pow,one_pow,pow_mul (2:ℝ) (265*Q)]
      ring
    _ < 1 := by
      rw [div_lt_one (by positivity),← pow_add]
      have a := mul_le_mul (anchor hq) (shift_cost hq hk) (by positivity) (by positivity)
      have b := mul_le_mul a (poly_cost hq hk hn) (by positivity) (by positivity)
      have c := mul_le_mul b (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (exp1 hq hk hn))
        (by positivity) (by positivity)
      have g := mul_le_mul c (r_cost Q) (by positivity) (by positivity)
      refine lt_of_le_of_lt (mul_le_mul g (s_cost hq) (by positivity) (by positivity)) ?_
      simp only [← pow_add]
      apply pow_lt_pow_right₀ (by norm_num)
      unfold p
      exact lt_of_eq_of_lt (by ring) (exp2 hq hk)

theorem exponential {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) : B^(128*Q) < mag c := by
  have hk : 36*Q-72+72=36*Q := by omega
  have hn : 92*Q-1+1=92*Q := by omega
  by_contra! hc
  exact (raw_lt hq hk hn).not_ge (compare sc hq hk hn hc)

end
end OMA.A274721.Bands
