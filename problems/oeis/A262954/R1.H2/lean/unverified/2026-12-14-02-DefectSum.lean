import AltLog

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem defect_step (he : 0<e) (hd : 0<d) (hl : e*(d+1)≤X) :
    |defect (X/((e:ℝ)*d)) - defect (X/((e:ℝ)*(d+1)))| ≤ 4*e/X := by
  have hx : 0<X := lt_of_lt_of_le (by positivity) hl
  have hu : 1≤(X:ℝ)/(e*(d+1:ℝ)) := (one_le_div (by positivity)).mpr (by exact_mod_cast hl)
  have hv : (X:ℝ)/(e*(d+1:ℝ))≤(X:ℝ)/(e*d:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  apply (defect_bound hu hv).trans_eq
  field_simp
  <;> ring

def remainder (X e n : ℕ) :=
    ∑ d∈Icc 1 n,base d/d * defect (X/((e:ℝ)*d))

theorem remainder_near (he : 0<e) (hn : 1≤n) (hl : e*n≤X) :
    |remainder X e n - avg base n * defect (X/((e:ℝ)*n))| ≤ 12*e*n/X := by
  induction n,hn using Nat.le_induction with
  | base => simp [remainder,avg];positivity
  | succ n hn ih =>
    specialize ih (by nlinarith)
    have hh := mul_le_mul (avg_base_bound n) (defect_step he hn hl) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hh
    rw [show remainder X e (n+1)=remainder X e n+
      base (n+1)/↑(n+1:ℕ)*defect (X/((e:ℝ)*↑(n+1:ℕ))) by
        rw [remainder,remainder,sum_Icc_succ_top (by omega)],avg_next]
    rw [add_mul,add_sub_add_right_eq_sub,Nat.cast_add,Nat.cast_one]
    apply (abs_sub_le _ (avg base n*defect (X/((e:ℝ)*n))) _).trans
    rw [← mul_sub]
    apply (add_le_add ih hh).trans_eq
    ring

theorem remainder_bound (he : 0<e) (hl : e≤X) :
    |remainder X e (X/e)|≤24 := by
  have hx := he.trans_le hl
  have hh := Nat.div_pos hl he
  have hl' := Nat.mul_div_le X e
  have hv : 1≤(X:ℝ)/(e*↑(X/e:ℕ)) := (one_le_div (by positivity)).mpr (by exact_mod_cast hl')
  have hu := defect_bound le_rfl hv
  rw [defect_one,sub_zero,div_one] at hu
  have hm := mul_le_mul (avg_base_bound (X/e)) (hu.trans
      (show 4*(1-1/((X:ℝ)/(e*↑(X/e:ℕ))))≤4 by
        linarith [show 0≤1/((X:ℝ)/(e*↑(X/e:ℕ))) by positivity])) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  have hn : 12*(e:ℝ)*↑(X/e:ℕ)/X≤12 := by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl') (by norm_num)
  exact le_trans (abs_sub_abs_le_abs_sub .. |>.trans (remainder_near he hh hl') |>.trans hn
    |> sub_le_iff_le_add.mp) (by linarith)

end
end A262954.LogMean

