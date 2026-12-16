import SumOver

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem tot_next (f : AF) (n : ℕ) : tot f (n+1) = tot f n + f (n+1) := by
  rw [tot,tot,sum_Icc_succ_top (by omega)]

theorem avg_next (f : AF) (n : ℕ) : avg f (n+1) = avg f n + f (n+1)/↑(n+1:ℕ) := by
  rw [avg,avg,sum_Icc_succ_top (by omega)]

theorem tot_sign (n : ℕ) :
    tot signOdd n = if n%4=1 ∨ n%4=2 then 1 else 0 := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [tot_next,ih,sign_res]
    split_ifs <;> first | omega | norm_num

theorem tot_sign_nn (n : ℕ) : 0≤tot signOdd n := by rw [tot_sign];split <;> norm_num

theorem tot_odd (n : ℕ) : tot oddId n=↑((n+1)/2:ℕ) := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [tot_next,ih,odd_apply]
    split
    · exact_mod_cast (show (n+1)/2+1=(n+1+1)/2 by omega)
    rw [add_zero]
    exact_mod_cast (show (n+1)/2=(n+1+1)/2 by omega)

theorem avg_sign_step (hn : 3≤n) :
    2/3 + tot signOdd n/n ≤ avg signOdd n := by
  induction n,hn using Nat.le_induction with
  | base =>
    norm_num [show (3:ℕ)=((0+1)+1)+1 by decide,avg_next,tot_sign,sign_res,show avg signOdd 0=0 by simp [avg]]
  | succ n hn ih =>
    rw [tot_next,avg_next,add_div,← add_assoc]
    apply add_le_add_left _ _
    apply le_trans _ ih
    exact add_le_add_right (div_le_div_of_nonneg_left (tot_sign_nn n) (by positivity)
      (by exact_mod_cast Nat.le_succ n)) _

theorem avg_sign_low (hn : 0<n) : 2/3≤avg signOdd n := by
  rcases le_or_gt 3 n with h|h
  · exact le_trans (le_add_of_nonneg_right (div_nonneg (tot_sign_nn n) (by positivity)))
      (avg_sign_step h)
  interval_cases n <;> norm_num [avg,sign_res,Finset.sum_Icc_succ_top]

theorem avg_sign_nn (n : ℕ) : 0≤avg signOdd n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h,avg]
  exact (by norm_num : (0:ℝ)≤2/3).trans (avg_sign_low h)

end
end A262954.LogMean

