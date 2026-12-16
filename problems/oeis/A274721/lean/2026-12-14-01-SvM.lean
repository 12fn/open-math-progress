import SvL
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def baseRate : ℝ := 503/500

theorem exp_cost (hk : 2000000 ≤ K) :
    (17:ℝ)^200 * (3*K)^2 * (2*K)^2 * 2^56 ≤ baseRate^K := by
  have x := e_linear (show 20000 ≤ K by omega)
  have hp := epos
  have t : (17:ℝ)^200 * 36 * 2^56 ≤ ε^K := by
    apply le_trans _ (exp_bound (a:=1100) (by omega))
    rw [show 1100=10*110 by decide,pow_mul]
    norm_num
  calc
    _ = ((17:ℝ)^200 * 36 * 2^56) * (K:ℝ)^4 := by ring
    _ ≤ ε^K * (ε^K)^4 := by gcongr
    _ = (ε^5)^K := by rw [← pow_mul ε 5,Nat.mul_comm 5 K,pow_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by unfold ε baseRate; norm_num) _

theorem frac (_hr : 1500000 ≤ R) (hk : K = 24*R) :
    (B^(64*R))^(6*K+84) ≤ ((80:ℝ)^R)^K * (2^7)^K := by
  have h : B^384 ≤ 80 := by
    rw [show 384=64*6 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by have := bpos; positivity)
      (by unfold B;norm_num : B^64 ≤ 207/100) _).trans (by norm_num)
  rw [pow_add]
  have := bpos
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [pow_mul (B^(64*R)) 6,← pow_mul B _ 6,show 64*R*6=384*R by ring,pow_mul]
    gcongr
  · rw [pow_mul B 64,← pow_mul _ R 84,← pow_mul (2:ℝ),show 7*K=2*(R*84) by omega,pow_mul (2:ℝ)]
    exact pow_le_pow_left₀ (by positivity) (by unfold B; norm_num) _

theorem sqrt_bound (hr : 1500000 ≤ R) :
    Real.sqrt 2 ^ (11*R*(11*R+1)) ≤ (2:ℝ)^(61*(R*R)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt (by norm_num),← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

def rate : ℝ :=
  baseRate^576 * 17^384 * 80^24 * 2^637 * 96^121 / 45^576

theorem rate_lt : rate < 1 := by
  unfold rate
  rw [div_lt_one (by positivity),show 576=24*24 by decide,pow_mul,pow_mul (45:ℝ),
    show 384=16*24 by decide,pow_mul (17:ℝ),
    show 637=26*24+13 by decide,pow_add,pow_mul (2:ℝ)]
  have t : baseRate^24 * 17^16 * 80 * 2^26 ≤ (45:ℝ)^24 / 14498734194 := by
    unfold baseRate
    norm_num
  have p := bpos
  have h : 0 < baseRate := by unfold baseRate; norm_num
  rw [← mul_assoc _ (((2:ℝ)^26)^24),← mul_pow,← mul_pow,← mul_pow]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) t 24) (by positivity)) (by positivity))
  rw [div_pow]
  field_simp
  norm_num

end
end OMA.A274721.Split
