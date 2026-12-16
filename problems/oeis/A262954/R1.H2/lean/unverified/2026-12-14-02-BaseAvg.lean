import ForcedLow

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem odd_count_error (hd : 0 < d) (X : ℕ) :
    |2 * tot oddId (X/d) - X/(d:ℝ)| ≤ 1 := by
  rw [tot_odd]
  have h₁ : (↑(X/d:ℕ):ℝ) ≤ (X:ℝ)/d := Nat.cast_div_le
  have h₂ := Nat.lt_floor_add_one ((X:ℝ)/d)
  rw [Nat.floor_div_eq_div] at h₂
  have h₃ : 2 * (↑((X/d+1)/2:ℕ):ℝ) ≤ ↑(X/d:ℕ)+1 := by
    exact_mod_cast (show 2*((X/d+1)/2) ≤ X/d+1 by omega)
  have h₄ : (↑(X/d:ℕ):ℝ) ≤ 2 * ↑((X/d+1)/2:ℕ) := by
    exact_mod_cast (show X/d ≤ 2*((X/d+1)/2) by omega)
  rw [abs_le]
  constructor <;> linarith

theorem avg_base_error (X : ℕ) :
    |2*tot signOdd X - X*avg base X| ≤ X := by
  rw [← base_odd,tot_conv,avg,mul_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (plus_bound X)
  refine sum_le_sum fun d hd => ?_
  rw [show 2 * (base d * tot oddId (X/d)) - X * (base d / (d:ℝ)) =
    base d * (2*tot oddId (X/d)-X/(d:ℝ)) by ring,abs_mul,base_abs]
  exact mul_le_of_le_one_right (plus_nn _) (odd_count_error (mem_Icc.mp hd).1 X)

theorem avg_base_bound (X : ℕ) : |avg base X| ≤ 3 := by
  rcases Nat.eq_zero_or_pos X with h|h
  · simp [h,avg]
  have hl : (1:ℝ)≤X := by exact_mod_cast h
  have ha := abs_le.mp (avg_base_error X)
  have hh : |(X:ℝ)*avg base X|≤X*3 := by
    rw [tot_sign] at ha
    rw [abs_le]
    split at ha <;> constructor <;> linarith
  rw [abs_mul,Nat.abs_cast] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end
end A262954.LogMean

