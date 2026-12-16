import D89
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem psi_stage (ht : 0 < t) {d : ℕ} (hd : 0 < d) (h : d*30 ∣ t) :
    psi (↑(t/d):ℝ) ≤ 4/3*((t:ℝ)/d)*log 2 + 2*log t + psi (↑(t/(d*6)):ℝ) := by
  have hv := Nat.div_pos (Nat.le_of_dvd ht (dvd_of_mul_right_dvd h)) hd
  have ha := (A_bounds hv (Nat.dvd_div_of_mul_dvd h)).2
  have hh := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hv)
    (Nat.cast_le.mpr (Nat.div_le_self t d))
  have he := psi_short (t/d)
  rw [Nat.div_div_eq_div_mul] at he
  have ht' : (↑(t/d):ℝ) = (t:ℝ)/d := Nat.cast_div_charZero (dvd_of_mul_right_dvd h)
  rw [← ht']
  linarith

theorem psi_four (ht : 0 < t) (hd : 6480 ∣ t) :
    psi t ≤ 161/100 * (t:ℝ) * log 2 + 8*log t := by
  have hu := psi_stage ht (by decide : 0 < 1) (dvd_trans (by decide) hd)
  have hv := psi_stage ht (by decide : 0 < 6) (dvd_trans (by decide) hd)
  have hw := psi_stage ht (by decide : 0 < 36) (dvd_trans (by decide) hd)
  have hx := psi_stage ht (by decide : 0 < 216) (dvd_trans (by decide) hd)
  have hy := psi_le_const_mul_self (x:=↑(t/1296:ℕ)) (by positivity)
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_div_charZero
    (dvd_trans (by decide : 1296 ∣ 6480) hd)] at hy
  norm_num at hu hv hw hx hy
  rw [Nat.cast_div_charZero (dvd_trans (by decide : 1296 ∣ 6480) hd)] at hx
  norm_num at hx
  linarith only [hu,hv,hw,hx,hy,mul_lt_mul_of_pos_right Real.log_two_gt_d9
    (Nat.cast_pos (α:=ℝ) |>.mpr ht)]

theorem theta_gap (ht : 0 < t) :
    theta (↑(2*t:ℕ):ℝ) - theta t ≤ (intervalCount t:ℝ)*log ↑(2*t:ℕ) := by
  have hh : t.primesLE ⊆ (2*t).primesLE := Nat.primesLE_mono (by omega)
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub hh]
  have hc : ((2*t).primesLE \ t.primesLE).card = intervalCount t := by
    rw [card_sdiff_of_subset hh,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,intervalCount]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  exact Real.log_le_log (Nat.cast_pos.mpr h.2.pos) (Nat.cast_le.mpr h.1)

end

end A239428.Explicit
