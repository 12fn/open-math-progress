import DefectSum

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem decompose_log (hx : 0<X) (he : 0<e) (hd : 0<d) :
    log (X/((e:ℝ)*d)) = log ((X:ℝ)/e)-log d := by
  rw [← div_div,log_div (by positivity) (by positivity)]

theorem linear_error (he : 0<e) (hl : e≤X) :
    |avg signOdd (X/e) -
      (logAvg base ((X:ℝ)/e)/2 + cOdd * avg base (X/e))| ≤ 2 := by
  have hx := he.trans_le hl
  rw [← base_odd,avg_conv,logAvg,Nat.floor_div_eq_div,sum_div,show avg base (X/e)=∑ d∈Icc 1 (X/e),base d/d from rfl,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=(∑ d∈Icc 1 (X/e), 2*e*plus d/X))
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
    have hh := avg_odd_near (show 0<X/((e:ℝ)*d) by positivity)
      (floor_cover (by positivity))
    rw [← Nat.cast_mul,Nat.floor_div_eq_div,← Nat.div_div_eq_div_mul,Nat.cast_mul,
      decompose_log hx he hd₀] at hh
    apply le_trans _ ((mul_le_mul_of_nonneg_left hh (abs_nonneg (base d/(d:ℝ)))).trans ?_)
    · rw [← abs_mul]
      exact le_of_eq (congrArg abs (by ring))
    rw [abs_div,Nat.abs_cast,base_abs]
    apply le_of_eq
    field_simp
  rw [← sum_div,← mul_sum,div_le_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_mul_of_nonneg_left (plus_bound _) (Nat.cast_nonneg e)).trans
    (by exact_mod_cast Nat.mul_div_le X e)

theorem linear_bound (he : 0<e) (hl : e≤X) :
    |logAvg base ((X:ℝ)/e)| ≤ 12 := by
  have ha := mul_le_mul odd_c_bounds.2 (avg_base_bound (X/e)) (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg odd_c_bounds.1,← abs_mul] at ha
  have hh := abs_le.mp ha
  rw [abs_le]
  constructor <;> linarith only [hh,avg_sign_nn (X/e),avg_sign_upper (X/e),
    abs_le.mp (linear_error he hl)]

end
end A262954.LogMean

