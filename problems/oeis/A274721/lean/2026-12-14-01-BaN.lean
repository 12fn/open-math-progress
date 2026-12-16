import BaM
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem anchor (hq : 800000 ≤ Q) :
    (17:ℝ)^pay Q ≤ 2^(3669*(Q*Q)) := by
  have h : pay Q ≤ 897*(Q*Q) := by
    unfold pay
    nlinarith
  apply le_trans (pow_le_pow_right₀ (by norm_num) h)
  rw [pow_mul,pow_mul (2:ℝ)]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 897=56*16+1 by decide,show 3669=229*16+5 by decide,
    pow_succ,pow_mul (17:ℝ),pow_add,pow_mul (2:ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)
    (by positivity) (by positivity)

theorem shift_cost (hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    (B^(128*Q))^(232*Q-K) ≤ 2^(693*(Q*Q)) := by
  have a : 1 ≤ B := by unfold B; norm_num
  have b : B^128 ≤ 45/4 := by unfold B; norm_num
  have h : 232*Q-K ≤ 198*Q := by omega
  apply le_trans (pow_le_pow_right₀ (one_le_pow₀ a) h)
  rw [pow_mul B,← pow_mul (B^128),show Q*(198*Q)=2*(99*(Q*Q)) by ring,pow_mul,
    show 693*(Q*Q) = 7*(99*(Q*Q)) by ring,pow_mul (2:ℝ)]
  have := bpos
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (by positivity) b 2).trans (by norm_num)) _

theorem r_cost (Q : ℕ) :
    (96:ℝ)^(22*Q*(22*Q)) ≤ 2^(3190*(Q*Q)) := by
  rw [show 22*Q*(22*Q)=22*(22*(Q*Q)) by ring,show 3190*(Q*Q)=145*(22*(Q*Q)) by ring,
    pow_mul (96:ℝ),pow_mul (2:ℝ)]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem s_cost (hq : 800000 ≤ Q) :
    Real.sqrt 2^(22*Q*(22*Q+1)) ≤ (2:ℝ)^(243*(Q*Q)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt (by norm_num),← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

theorem large_power {r : ℕ} (hr : 30 ≤ r) : 20000*(r+1) ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

theorem poly_cost (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    (N+2:ℝ)^(K+K) * (2*K).factorial ≤ 2^(2*(Q*Q)) := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^(2*K)) := by
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have t : (2*(K:ℝ)) ≤ N+2 := by exact_mod_cast (show 2*K ≤ N+2 by omega)
  have b : (N:ℝ)+2 ≤ 2^(Q/100) := by
    exact_mod_cast (show N+2 ≤ 20000*(Q/100+1) by omega).trans
      (large_power (by omega))
  have a : (Q/100)*(K+K+2*K) ≤ 2*(Q*Q) := by
    have y := Nat.mul_le_mul (show 100*(Q/100) ≤ Q by omega)
      (show K+K+2*K ≤ 144*Q by omega)
    nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (e.trans (pow_le_pow_left₀ (by positivity) t _)) (by positivity)) ?_
  rw [← pow_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) b _)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) a

end
end OMA.A274721.Bands
