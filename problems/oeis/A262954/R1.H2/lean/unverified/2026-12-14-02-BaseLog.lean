import PlusBound

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def kernel (X d : ℕ) := log (X:ℝ) - log (d:ℝ) + eulerMascheroniConstant
def baseline (X e : ℕ) := ∑ d∈Icc 1 (X/e), (base d/d) * kernel X (e*d)

theorem kernel_error (hx : 0<X) (he : 0<e) (hd : 0<d) :
    |(base d/d) * avg allId (X/e/d) - (base d/d) * kernel X (e*d)| ≤
      plus d*e/X := by
  have hh (Y : ℕ) : avg allId Y = Uniform.harm Y := by
    rw [Uniform.harm_eq,avg]
    exact sum_congr rfl fun i hi => by rw [all_apply (mem_Icc.mp hi).1]
  rw [hh,Nat.div_div_eq_div_mul,← mul_sub,abs_mul,abs_div,Nat.abs_cast,base_abs,kernel,← sub_sub]
  apply (mul_le_mul_of_nonneg_left (Uniform.harm_one hx (Nat.mul_pos he hd))
    (div_nonneg (plus_nn d) (Nat.cast_nonneg _))).trans_eq
  push_cast;field_simp

theorem base_log_diff (hx : 0<X) (he : 0<e) :
    |avg (base*allId) (X/e)-baseline X e| ≤ 1 := by
  rw [avg_conv,baseline,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun d hd => kernel_error hx he (mem_Icc.mp hd).1).trans
  rw [← sum_div,← sum_mul,div_le_iff₀ (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right (plus_bound (X/e)) (Nat.cast_nonneg e)).trans
  exact_mod_cast Nat.div_mul_le_self X e

theorem baseline_low (he : 0<e) (hl : e≤X) : 1/6 ≤ baseline X e := by
  have hx := he.trans_le hl
  have ha := Nat.div_pos hl he
  by_cases h : 3≤X/e
  · linarith only [base_lower h,(abs_le.mp (base_log_diff hx he)).2]
  have hb : base 2=0 := by simpa using base_pow Nat.prime_two (by decide : 0<1)
  have hk : 1/6 ≤ kernel X e := by
    have hm := log_le_log (show (0:ℝ)<e by positivity) (Nat.cast_le.mpr hl)
    unfold kernel
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  rcases (show X/e=1 ∨ X/e=2 by omega) with hh|hh <;>
    norm_num [baseline,hh,sum_Icc_succ_top,base_mult.1,hb] <;> exact hk

end
end A262954.LogMean

