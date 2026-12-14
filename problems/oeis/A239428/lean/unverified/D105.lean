import D104
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


variable {G : ℕ}

theorem theta_low (hg : 25 ≤ G) (hd : 30 ∣ t) (hu : t ≤ 2^G) (hs : 400*G^2 ≤ t) :
    118/100*(t:ℝ)*log 2 ≤ theta t := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hs
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₂ : 20*(G:ℝ) ≤ Real.sqrt t := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,show (20:ℝ)^2=400 by norm_num]
    exact_mod_cast hs
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (t:ℝ))
  rw [Real.mul_self_sqrt (by positivity)] at h₃
  have hh := (A_bounds ht hd).1.trans (psi_sandwich _).1
  have hl := log_limit ht hu
  have he := psi_sub_theta_le h₁
  have ha : 1000*(G:ℝ) ≤ t := by
    exact_mod_cast (by nlinarith : 1000*G ≤ t)
  have hb : (25:ℝ) ≤ G := by exact_mod_cast hg
  have hc := Real.log_two_gt_d9
  linarith only [hh,he,hl,hb,hc,mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (t:ℝ)),
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ log 2),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ log 2),
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ log 2)]

theorem theta_high (hg : 25 ≤ G) (hd : 6480 ∣ t) (hu : t ≤ 2^G) (hs : 800*G ≤ t) :
    theta t ≤ 162/100*(t:ℝ)*log 2 := by
  have ht : 0 < t := by omega
  have hh := (theta_le_psi _).trans (psi_four ht hd)
  have hl := log_limit ht hu
  have he : 800*(G:ℝ) ≤ t := by exact_mod_cast hs
  linarith only [hh,hl,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ log 2)]

end

end A239428.Explicit
