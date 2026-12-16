import Smem
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def LineSeparation (R p : ℕ) : Prop :=
  ∀ a b q r g : ℕ, q.Prime → r.Prime →
    a*q < p^2 → a*q - carmichael (a*q) = p →
    b*r < p^2 → b*r - carmichael (b*r) = p →
    a*q ≠ b*r → g ∣ a → g ∣ b →
      (R:ℝ) * Real.log g < 2560 * Real.log p ∨
      (R:ℝ) * (Real.log g + Real.log p - Real.log a - Real.log b) < 2560 * Real.log p

theorem lines_regular : Regular LineSeparation := by
  refine ⟨boxOut,boxOut_light,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR p hp hsc Y hpY hy hout
    a b q r g hq hr hk he hl hf hne hg hg'
  have h2 := (level_ge R).trans_lt (scale_prime hsc hR)
  have ha := (row_in_lines hp h2 hq hk he).1
  have hb := (row_in_lines hp h2 hr hl hf).1
  have hg0 := Nat.pos_of_dvd_of_pos hg ha
  have hY : p < Y := by omega
  have hY0 : 0 < Y := by omega
  have hs := scale_compare hR hsc hy (by omega)
  have ht : 0 < meetThreshold R Y := Real.exp_pos _
  have hR0 : (0:ℝ) < R := by positivity
  have h1 : (R:ℝ) * Real.log (meetThreshold R Y) ≤ 2560 * Real.log p := by
    rw [meetThreshold,Real.log_exp,mul_div_cancel₀ _ hR0.ne']
    linarith only [hs]
  rcases outside_boxes hp h2 hY hq hr hk he hl hf hne hg hg' hout with h|h
  · left
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (Real.log_lt_log (by positivity) h) hR0) h1
  · right
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hR0) h1
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h'
    linarith only [h',Real.log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le.mpr hY.le)]
#print axioms lines_regular
end OMA.A277312
