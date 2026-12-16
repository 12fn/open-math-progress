import BaK
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def B : ℝ := 1019/1000

theorem bpos : 0 < B := by unfold B; norm_num

theorem scale265 (hn : N+1 = 92*Q) :
    Real.sqrt 2 ^ (N-2*(22*Q)) * 2^(265*Q) ≤ 96^(2*(22*Q)) := by
  have h : Real.sqrt 2 ^ (N-2*(22*Q)) ≤ Real.sqrt 2^(2*(24*Q)) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^(265*Q))).trans ?_
  rw [pow_mul,Real.sq_sqrt (by norm_num),← pow_add,show 24*Q+265*Q=289*Q by omega,
    show 2*(22*Q)=44*Q by omega,pow_mul,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 289=17*17 by decide,pow_mul]
  norm_num

theorem base265 (hq : 800000 ≤ Q) :
    (22:ℝ)*2^(265*Q) ≤ (4123/1000)^(128*Q)*B^(128*Q) := by
  have t := (show (22:ℝ) ≤ 2^5 by norm_num).trans (exp_bound (b:=Q) (by omega))
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by have := epos; positivity)
  rw [show 265=5*53 by decide,pow_mul (2:ℝ)]
  unfold ε B
  norm_num

open OMA.A274721.Near (norm_short diff_pow norm_w)

theorem small_error {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hr : 800000 ≤ Q) {j : ℕ} (hj : j < 12) :
    ‖twist (128*Q) c ^ j - 1‖ ≤ B^(128*Q) / (2^(265*Q) * mag c) := by
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (norm_short sc))
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_identity _ sc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(128*Q) by positivity)
  refine le_trans ?_ (base265 hr)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (128*Q))
    (diff_pow _ (norm_w sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(128*Q) * ‖twist (128*Q) c ^ j - 1‖) * (2^(265*Q) * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ 2^(265*Q) * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (128*Q) c - 1‖ * (‖ι J‖^(128*Q) * ‖ι c‖))) * 2^(265*Q) := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ _ := by
      rw [t]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end OMA.A274721.Bands
