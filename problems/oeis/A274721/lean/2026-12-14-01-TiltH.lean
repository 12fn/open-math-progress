import TiltF
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)

theorem power_comparison {x : ℝ} {a b u v : ℕ} (hx : 0 ≤ x) (ha : a ≠ 0)
    (hab : x^a ≤ 2^b) (h : b*u ≤ v*a) : x^u ≤ 2^v := by
  apply (pow_le_pow_iff_left₀ (pow_nonneg hx _) (by positivity) ha).mp
  rw [← pow_mul,← pow_mul,Nat.mul_comm u,pow_mul x]
  apply (pow_le_pow_left₀ (pow_nonneg hx a) hab u).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem anchor (hq : 800000 ≤ Q) : (17:ℝ)^pay Q ≤ 2^(3663*(Q*Q)) := by
  apply power_comparison (a:=57) (b:=233) (by norm_num) (by decide) (by norm_num)
  unfold pay
  nlinarith [Nat.mul_le_mul_right Q hq]

theorem r_cost (Q : ℕ) :
    (91:ℝ)^(22*Q*(22*Q)) ≤ 2^(3150*(Q*Q)) := by
  apply power_comparison (a:=61) (b:=397) (by norm_num) (by decide) (by
    rw [show 397=198*2+1 by decide,pow_succ (2:ℝ),pow_mul]; norm_num)
  nlinarith

theorem shift_cost (_hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    (B^(128*Q))^(232*Q-K) ≤ 2^(784*(Q*Q)+288*Q) := by
  have b : B^128 ≤ 2^4 := by unfold B; norm_num
  have bp := bpos
  rw [pow_mul B,← pow_mul (B^128),show 784*(Q*Q)+288*Q = 4*(Q*(232*Q-K)) by
      rw [show 232*Q-K = 196*Q+72 by omega]
      ring,pow_mul (2:ℝ)]
  exact pow_le_pow_left₀ (by positivity) b _

theorem margin (hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    (2:ℝ)^(9859*(Q*Q)+288*Q) < 2^(300*(Q*Q))*(S^Q)^K := by
  have sp := spos
  apply lt_of_pow_lt_pow_left₀ 12 (by positivity)
  rw [mul_pow,← pow_mul (S^Q),← pow_mul S,Nat.mul_comm K 12,← Nat.mul_assoc Q 12 K,
    Nat.mul_comm Q 12,Nat.mul_assoc 12 Q K,pow_mul S]
  have h : (2:ℝ)^(264*12+19) ≤ S^12 := by
    unfold S
    rw [mul_pow,← pow_mul,pow_add]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h (Q*K)) (by positivity))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  nlinarith [congrArg (fun i => i*Q) hk,Nat.mul_le_mul_right Q hq]

end
end OMA.A274721.Tilt
