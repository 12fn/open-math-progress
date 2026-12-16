import D90
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem log_limit (ht : 0 < t) (hu : t ≤ 2^m) :
    log t ≤ m*log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hu)

theorem level_gap (ht : 0 < t) (hd : 6480 ∣ t) (hu : 2*t ≤ 2^m)
    {r : ℕ} (hr : 2*t ≤ r^2) :
    99*t ≤ 100*(m*intervalCount t + 2 + 11*m + 2*r*m) := by
  have h₀ : (1:ℝ) ≤ ↑(2*t:ℕ) := by exact_mod_cast (show 1 ≤ 2*t by omega)
  have hh : Real.sqrt ↑(2*t:ℕ) ≤ (r:ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hr⟩
  have hlog := log_limit (by omega : 0 < 2*t) hu
  have hl := log_limit ht (show t ≤ 2^m by omega)
  have hac := dvd_trans (by decide : 30 ∣ 6480) hd
  have ha := (A_bounds (by omega : 0 < 2*t) (dvd_mul_of_dvd_right hac 2)).1.trans
    (psi_sandwich _).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha
  have he := psi_sub_theta_le h₀
  have hsum := mul_le_mul hh hlog (Real.log_nonneg h₀) (by positivity)
  have hv := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (intervalCount t))
  have hp := theta_gap ht
  have hb := psi_four ht hd
  have hw := theta_le_psi t
  norm_num at he hsum hp hv hlog
  have hi : (99:ℝ)*t ≤ 100*((m:ℝ)*intervalCount t + 2 + 11*m + 2*r*m) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [hl,ha,he,hsum,hv,hp,hb,hw,hlog,Real.log_two_gt_d9]
  exact_mod_cast hi

theorem many_levels (hd : 30 ∣ t) (hu : t ≤ 2^m) :
    13*t ≤ 10*(m*Nat.primeCounting t + 2 + 3*m) := by
  rcases Nat.eq_zero_or_pos t with h|h
  · simp [h]
  have ha := ((A_bounds h hd).1.trans (psi_sandwich _).1).trans
    (psi_le_primeCounting_mul_log t)
  have hl := log_limit h hu
  have hv := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting t))
  have hi : (13:ℝ)*t ≤ 10*((m:ℝ)*Nat.primeCounting t + 2 + 3*m) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [ha,hl,hv,Real.log_two_gt_d9]
  exact_mod_cast hi

end

end A239428.Explicit
