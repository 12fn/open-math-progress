import CleanTransfer

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

def cleanLoss (n b L Z : ℕ) :=
    ∑ i∈cleanLine n b L, ((res n (point n (b+i))).divisors.card:ℝ)*loss Z (res n (point n (b+i)))

def revenue (f : AF) (X A B : ℕ) :=
    2/3*(log X-log A)*bulk f B A - 160*avg (f*plus) X

theorem Ladder.clean_pressure (w : Ladder X A B Y) (hf : ¬GoalAt n) (hn : (2*H)^4≤n)
    (hh : b+L≤H) (he : emptyLine n b L) :
    cleanError n b L X A B Y ≤ cleanLoss n b L (X*Y) -
      cleanCount n b L * revenue (unram n) X A B := by
  rw [w.clean_eq hn hh]
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left (w.gain (unram_nn n)) (by
    unfold cleanCount;positivity))
  refine sum_le_sum fun i hi => (le_abs_self _).trans (w.miss ?_ ?_)
  · unfold res;omega
  have ht := mem_range.mp (mem_filter.mp hi).1
  exact MainWeight.miss_zero hf hn (by omega : b+i<H) (he i ht)

def pressed (n b L : ℕ) : Prop :=
    ∀ X A B Y, Ladder X A B Y → cleanError n b L X A B Y ≤
      cleanLoss n b L (X*Y) - cleanCount n b L * revenue (unram n) X A B

theorem forced_clean (hf : ¬GoalAt n) (hn : (4*L)^4≤n) :
    pressed n 0 L ∨ pressed n L L := by
  have hh : (2*(2*L))^4≤n := by rw [show 2*(2*L)=4*L by omega]; exact hn
  rcases empty_half hf L with h|h
  · exact .inl fun _ _ _ _ w => w.clean_pressure hf hh (by omega) h
  exact .inr fun _ _ _ _ w => w.clean_pressure hf hh (by omega) h

theorem yield_goal (hn : (4*L)^4≤n) (h : ∀ b, b=0 ∨ b=L →
    ∃ X A B Y, Ladder X A B Y ∧ cleanLoss n b L (X*Y) -
      cleanCount n b L * revenue (unram n) X A B < cleanError n b L X A B Y) :
    GoalAt n := by
  by_contra hf
  rcases forced_clean hf hn with hp|hp
  · obtain ⟨_,_,_,_,w,hw⟩ := h 0 (.inl rfl)
    exact hw.not_ge (hp _ _ _ _ w)
  obtain ⟨_,_,_,_,w,hw⟩ := h L (.inr rfl)
  exact hw.not_ge (hp _ _ _ _ w)

end
end A262954.LogMean

