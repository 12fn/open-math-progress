import EmptyLine

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
variable {S : Finset ℕ}

def centered (n X b L : ℕ) :=
    ∑ d∈Icc 1 X, (weight n d*kernel X d) *
        ((hits n d b L).card - (L:ℝ)*(blocked n d).card/d)

theorem centered_eq (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X) :
    centered n X b L =
    (∑ i∈range L, score n X (res n (point n (b+i)))) - L*forecast (rated n) X := by
  rw [score_hits hn hh hx,forecast,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by rw [rated_apply];ring

theorem empty_centered (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X)
    (he : emptyLine n b L) : centered n X b L ≤ -(L:ℝ)/6 := by
  rw [centered_eq hn hh hx,sum_eq_zero (fun i hi => empty_score hf hn hh he (mem_range.mp hi) X),
    zero_sub,neg_div,neg_le_neg_iff,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (uniform_forecast n (by omega)) (Nat.cast_nonneg _)

theorem shortfall_required (hf : ¬GoalAt n) (hn : (4*L)^4≤n) :
    ∃ b, (b=0 ∨ b=L) ∧ ∀ X : ℕ, 8*n+1≤X → centered n X b L ≤ -(L:ℝ)/6 := by
  have hh : (2*(2*L))^4≤n := by rw [show 2*(2*L)=4*L by omega]; exact hn
  rcases empty_half hf L with h|h
  · exact ⟨0,.inl rfl,fun _ hx => empty_centered hf hh (by omega) hx h⟩
  exact ⟨L,.inr rfl,fun _ hx => empty_centered hf hh (by omega) hx h⟩

theorem goal_of_centered (hn : (4*L)^4≤n)
    (h : ∀ b, (b=0 ∨ b=L) → ∃ X, 8*n+1≤X ∧ -(L:ℝ)/6 < centered n X b L) : GoalAt n := by
  by_contra hf
  obtain ⟨b,hb,hh⟩ := shortfall_required hf hn
  obtain ⟨X,hx,hv⟩ := h b hb
  exact hv.not_ge (hh X hx)

end
end A262954.LogMean

