import SvJ
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

open OMA.A274721.Near

def B : ℝ := 5057/5000

theorem bpos : 0 < B := by unfold B; norm_num

theorem a45 (hr : 1500000 ≤ R) (hk : K = 24*R) (hd : d = 11*R) (hn : N = 2*K+23) :
    Real.sqrt 2 ^ (N-2*d) * 45^K ≤ 96^(2*d) := by
  have t : (Real.sqrt 2)^23 ≤ ε^R := by
    refine le_trans ?_ (exp_bound (a:=23) (by omega))
    gcongr
    norm_num
  rw [show N-2*d = 26*R+23 by omega,pow_add,show 26*R = 2*(13*R) by omega,pow_mul,
    Real.sq_sqrt (by norm_num),hk,show 2*d=22*R by omega]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity))
    (by positivity))
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by have := epos; positivity) (by unfold ε; norm_num) _

theorem b45 (hr : 1500000 ≤ R) (hk : K = 24*R) :
    (22:ℝ)*45^K ≤ (4123/1000)^(64*R)*B^(64*R) := by
  have t := (show (22:ℝ) ≤ 2^5 by norm_num).trans (exp_bound (b:=R) (by omega))
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [hk,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by have := epos; positivity) (by unfold ε B; norm_num) _

theorem small_error {c : GaussianInt} (sc : (J^(64*R)*c).im = -1)
    (hr : 1500000 ≤ R) (hk : K = 24*R) {j : ℕ} (hj : j < 12) :
    ‖twist (64*R) c ^ j - 1‖ ≤ B^(64*R) / (45^K * mag c) := by
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (norm_short sc))
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_identity _ sc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(64*R) by positivity)
  refine le_trans ?_ (b45 hr hk)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (64*R))
    (diff_pow _ (norm_w sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(64*R) * ‖twist (64*R) c ^ j - 1‖) * (45^K * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ 45^K * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (64*R) c - 1‖ * (‖ι J‖^(64*R) * ‖ι c‖))) * 45^K := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ _ := by
      rw [t]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end OMA.A274721.Split
