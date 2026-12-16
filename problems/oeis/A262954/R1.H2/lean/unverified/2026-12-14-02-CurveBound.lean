import LogConv

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem curved_zero (hl : X<e) : curved X e=0 := by
  simp [curved,Nat.div_eq_of_lt hl]

theorem curved_bound (hx : 0<X) (he : 0<e) (hn : X≤n) :
    |curved X e - avg signOdd n*rise X e| ≤ 40 := by
  rcases le_or_gt e X with hl|hl
  · have hu : 1≤(X:ℝ)/e := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hl)
    have hv : (X:ℝ)/e≤n := (div_le_self (by positivity) (by exact_mod_cast he)).trans
      (Nat.cast_le.mpr hn)
    have hh := sign_log hu hv
    rw [curvature he hl] at hh
    have ht := mul_le_mul odd_c_bounds.2 (linear_bound he hl) (abs_nonneg _) (by norm_num)
    rw [← abs_of_nonneg odd_c_bounds.1,← abs_mul] at ht
    rw [rise_eq he hl,abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp hh,abs_le.mp (remainder_bound he hl)]
  rw [curved_zero hl,rise_zero hx hl.le,mul_zero,sub_zero,abs_zero]
  norm_num

def curvedSum (f : AF) (X : ℕ) := ∑ d∈Icc 1 X,f d/d*ramp X d

theorem curved_conv (f : AF) (X : ℕ) :
    curvedSum f X = ∑ e∈Icc 1 X, (f*plus) e/e * curved X e := by
  have hh := conv_sum (f*plus) base (fun n => ramp X n/n) X
  rw [mul_assoc,mul_comm plus base,base_inv,mul_one] at hh
  unfold curvedSum
  refine Eq.trans ?_ (hh.trans ?_)
  · exact sum_congr rfl fun d _ => by ring
  apply sum_congr rfl
  intro e _
  rw [curved,mul_sum]
  exact sum_congr rfl fun d _ => by push_cast;ring

theorem curved_extend (f : AF) (hn : X≤n) :
    curvedSum f X = ∑ e∈Icc 1 n, (f*plus) e/e * curved X e := by
  rw [curved_conv]
  apply sum_subset (Icc_subset_Icc le_rfl hn)
  intro e he h
  rw [mem_Icc] at he h
  rw [curved_zero (show X<e by omega),mul_zero]

end
end A262954.LogMean

