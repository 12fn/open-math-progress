import D102
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem theta_lower (ht : 0 < t) :
    (intervalCount t:ℝ)*log t ≤ theta (↑(2*t:ℕ):ℝ)-theta (↑t:ℝ) := by
  have hh : t.primesLE ⊆ (2*t).primesLE := Nat.primesLE_mono (by omega)
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub hh]
  have hc : ((2*t).primesLE \ t.primesLE).card = intervalCount t := by
    rw [card_sdiff_of_subset hh,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,intervalCount]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  apply Real.log_le_log (by positivity)
  apply Nat.cast_le.mpr
  exact le_of_not_ge fun hh => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hh,h⟩)

theorem interval_upper {r G : ℕ} (ht : 0 < t) (hd : 6480 ∣ t) (hl : 2^(G-4) ≤ t)
    (hu : 2*t ≤ 2^G) (hr : t ≤ r^2) :
    100*((G-4)*intervalCount t) ≤ 192*t + 100*(2+11*G+2*r*G) := by
  have hl' : ((G-4:ℕ):ℝ)*log 2 ≤ log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hl)
  have h₀ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : Real.sqrt t ≤ (r:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hr⟩
  have h₂ := log_limit (by omega : 0 < 2*t) hu
  have h₃ := log_limit ht (show t ≤ 2^G by omega)
  have he := psi_sub_theta_le h₀
  have hsum := mul_le_mul h₁ h₃ (Real.log_nonneg h₀) (by positivity)
  have hc := (A_bounds ht (dvd_trans (by decide : 30 ∣ 6480) hd)).1.trans
    (psi_sandwich _).1
  have hp := (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) _)).trans (theta_lower ht)
  have hb := (theta_le_psi _).trans (psi_four (by omega : 0 < 2*t) (dvd_mul_of_dvd_right hd 2))
  norm_num at h₂ hp hb
  have hi : 100*(((G-4:ℕ):ℝ)*intervalCount t) ≤ 192*t + 100*(2+11*G+2*r*G:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [h₂,h₃,hc,he,hsum,hp,hb,Real.log_two_gt_d9]
  exact_mod_cast hi

end

end A239428.Explicit
