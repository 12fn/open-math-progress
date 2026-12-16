import SignSum

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem plus_cut (X : ℕ) : tot plus X ≤ tot oddId X + tot plus (X/3) := by
  have he : (Icc 1 X).filter (fun d => d≤X/3) = Icc 1 (X/3) := by
    ext d
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  rw [← plus_sign,tot_conv,tot,tot,← he,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hp := plus_nn d
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  split
  · exact le_add_of_nonneg_left (mul_nonneg hp (tot_sign_nn _))
  next h =>
    have ha : 0<X/d := Nat.div_pos h₂ h₁
    have hb : X/d<3 := by rw [Nat.div_lt_iff_lt_mul h₁];omega
    rw [tot_sign,if_pos (by omega),mul_one,add_zero]

theorem plus_bound (X : ℕ) : tot plus X ≤ X := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    rcases Nat.eq_zero_or_pos X with h|h
    · simp [h,tot]
    apply (plus_cut X).trans
    rw [tot_odd]
    apply (add_le_add le_rfl (ih (X/3) (by omega))).trans
    exact_mod_cast (show (X+1)/2 + X/3 ≤ X by omega)

theorem two_avg (hn : 4≤n) : 7/6 ≤ avg (dyad*signOdd) n := by
  have hs : ({1,2,4} : Finset ℕ) ⊆ Icc 1 n := by
    intro i hi
    simp at hi
    rw [mem_Icc];omega
  rw [avg_conv]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=fun d : ℕ => dyad d/d * avg signOdd (n/d)) hs
    (fun d _ _ => mul_nonneg (div_nonneg (dyad_nn d) (by positivity)) (avg_sign_nn _)))
  have h₁ := dyad_mult.1
  have h₂ : dyad 2=1 := by simpa using dyad_pow Nat.prime_two (by decide : 0<1)
  have h₄ : dyad 4=1 := by simpa using dyad_pow Nat.prime_two (by decide : 0<2)
  norm_num [h₁,h₂,h₄]
  linarith [avg_sign_low (show 0<n by omega),avg_sign_low (show 0<n/2 by omega),
    avg_sign_low (show 0<n/4 by omega)]

theorem base_lower (hn : 3≤n) : 7/6 ≤ avg (base*allId) n := by
  rw [base_all]
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    have h₁ := dyad_mult.1
    have h₂ : dyad 2=1 := by simpa using dyad_pow Nat.prime_two (by decide : 0<1)
    have h₃ : dyad 3=0 := by simpa using dyad_pow Nat.prime_three (by decide : 0<1)
    rw [avg_conv]
    norm_num [sum_Icc_succ_top,h₁,h₂,h₃,avg,sign_res]
  exact two_avg h

end
end A262954.LogMean

