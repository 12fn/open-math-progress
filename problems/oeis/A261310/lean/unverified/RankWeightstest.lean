import Residues
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

def scale (t : ℕ) : ℚ := (20/21 : ℚ)^(t-24)
def price (t : ℕ) : ℚ := t * scale t
def cap (t : ℕ) : ℚ := t/830 - 1/23 + 1/(t:ℚ)
def ceiling (t : ℕ) : ℚ :=
  scale t * (((t:ℚ)^2+20*(t+21))/830 - t/23 +
    1 - 40/66 + 20*(t+20)/66^2)

theorem scale_pos (t : ℕ) : 0 < scale t := by unfold scale;positivity

theorem scale_next {t : ℕ} (ht : 24 ≤ t) : scale (t+1) = scale t * (20/21) := by
  unfold scale
  rw [show t+1-24=t-24+1 by omega,pow_succ]

theorem price_drop {t : ℕ} (ht : 46 ≤ t) :
    price t - price (t+1) = scale t * ((t:ℚ)-20)/21 := by
  rw [price,price,scale_next (by omega),Nat.cast_add,Nat.cast_one]
  ring

theorem price_anti {t : ℕ} (ht : 46 ≤ t) : price (t+1) ≤ price t := by
  apply sub_nonneg.mp
  rw [price_drop ht]
  have hh : (20:ℚ) ≤ t := by exact_mod_cast (by omega : 20 ≤ t)
  exact div_nonneg (mul_nonneg (scale_pos t).le (sub_nonneg.mpr hh)) (by norm_num)

theorem cap_pos {t : ℕ} (ht : 46 ≤ t) : 0 ≤ cap t := by
  have hh : (46:ℚ) ≤ t := by exact_mod_cast ht
  have : (0:ℚ) ≤ 1/(t:ℚ) := by positivity
  unfold cap;linarith

theorem ceiling_start : ceiling 46 < 98 / 100 := by
  norm_num [ceiling,scale]


set_option maxHeartbeats 500000 in
theorem ceiling_next {t : ℕ} (ht : 46 ≤ t) :
    (price t - price (t+1))*cap t + ceiling (t+1) ≤ ceiling t := by
  have hh : 0 < (t:ℚ) := by exact_mod_cast (by omega : 0 < t)
  rw [price_drop ht,ceiling,ceiling,cap,scale_next (by omega),Nat.cast_add,Nat.cast_one]
  apply sub_nonneg.mp
  have hv := scale_pos t
  convert (show 0 ≤ scale t * 20 * ((t:ℚ)-66)^2/(21*66^2*t) by positivity) using 1
  field_simp
  <;> ring

theorem ceiling_end {t : ℕ} (ht : 46 ≤ t) : price t * cap t ≤ ceiling t := by
  have hh : (46:ℚ) ≤ t := by exact_mod_cast ht
  have hv : 0 < (t:ℚ) := by linarith
  rw [price,cap,ceiling,mul_comm (t : ℚ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos t).le
  rw [mul_add,mul_one_div_cancel hv.ne']
  linarith

end ZeroSpacing.Profile

