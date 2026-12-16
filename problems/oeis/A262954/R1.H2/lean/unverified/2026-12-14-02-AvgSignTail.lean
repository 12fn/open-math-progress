import VarLog

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem avg_tail (hn : 0<n) (hm : n≤ m) :
    (avg signOdd m - avg signOdd n + (1-tot signOdd m)/m ≤ (1-tot signOdd n)/n) ∧
    (avg signOdd n - avg signOdd m + tot signOdd m/m ≤ tot signOdd n/n) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmp := hn.trans_le hm
    have hc : (m:ℝ)≤↑(m+1:ℕ) := by exact_mod_cast Nat.le_succ m
    have ht := tot_sign_nn m
    have ht' : 0≤1-tot signOdd m := by rw [tot_sign];split <;> norm_num
    have h₁ := div_le_div_of_nonneg_left ht (by positivity) hc
    have h₂ := div_le_div_of_nonneg_left ht' (by positivity) hc
    rw [avg_next,tot_next,add_div,← sub_sub,sub_div (1-tot signOdd m)]
    constructor <;> linarith only [ih,h₁,h₂]

theorem avg_sign_tail (hn : 0<n) (hm : n≤ m) :
    |avg signOdd m-avg signOdd n| ≤ 1/n := by
  have he := avg_tail hn hm
  have h (k) : 0≤tot signOdd k ∧ tot signOdd k≤1 := by
    rw [tot_sign];split <;> norm_num
  have ha := div_nonneg (h m).1 (Nat.cast_nonneg (α:=ℝ) m)
  have hb := div_nonneg (sub_nonneg.mpr (h m).2) (Nat.cast_nonneg (α:=ℝ) m)
  have hc := div_le_div_of_nonneg_right (h n).2 (Nat.cast_nonneg (α:=ℝ) n)
  have hd := div_le_div_of_nonneg_right (sub_le_self 1 (h n).1) (Nat.cast_nonneg (α:=ℝ) n)
  rw [abs_le]
  constructor <;> linarith only [he,ha,hb,hc,hd]

end
end A262954.LogMean

