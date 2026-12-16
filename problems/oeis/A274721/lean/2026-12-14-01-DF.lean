import DE
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}

def S : ℝ := 2^265 * (1636/1000)
def B : ℝ := 102256/100000
theorem spos : 0 < S := by unfold S; positivity
theorem bpos : 0 < B := by unfold B; positivity

theorem scale_S (hn : N+1 = 92*Q) (hk : K+72=36*Q) :
    Real.sqrt 2 ^ (N-2*(22*Q)) * τ^(2*K) * S^Q ≤ 91^(2*(22*Q)) * τ^N := by
  have h : Real.sqrt 2 ^ (N-2*(22*Q)) ≤ Real.sqrt 2^(2*(24*Q)) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have tp := τ_pos
  have a := spos
  have h1 : (2:ℝ)^24 * S ≤ 91^44 * τ^20 := by
    unfold τ S
    rw [show 265=53*5 by decide,pow_mul]
    norm_num
  rw [pow_mul,Real.sq_sqrt (by norm_num)] at h
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (pow_nonneg a.le _)) (pow_nonneg tp.le _)).trans ?_
  rw [pow_mul,← mul_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 Q)
    (pow_nonneg tp.le _)).trans
  rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add,show 2*(22*Q)=44*Q by omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ τ_ge (by omega)) (by positivity)

theorem base_S (hq : 800000 ≤ Q) :
    (22:ℝ)*S^Q ≤ (4123/1000)^(128*Q)*B^(128*Q) := by
  have t := (show (22:ℝ) ≤ 2^5 by norm_num).trans (exp_bound (b:=Q) (by omega))
  have := spos
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by have := epos; positivity)
  unfold ε B S
  rw [show 265=53*5 by decide,pow_mul (2:ℝ)]
  norm_num

open OMA.A274721.Near (norm_short diff_pow norm_w)

theorem small_error {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hr : 800000 ≤ Q) {j : ℕ} (hj : j < 12) :
    ‖twist (128*Q) c ^ j - 1‖ ≤ B^(128*Q) / (S^Q * mag c) := by
  have := spos
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (norm_short sc))
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_identity _ sc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(128*Q) by positivity)
  refine le_trans ?_ (base_S hr)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (128*Q))
    (diff_pow _ (norm_w sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(128*Q) * ‖twist (128*Q) c ^ j - 1‖) * (S^Q * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ S^Q * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (128*Q) c - 1‖ * (‖ι J‖^(128*Q) * ‖ι c‖))) * S^Q := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ _ := by
      rw [t]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)


end
end OMA.A274721.Tilt
