import SignBins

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

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

def cascade (n b L D X : ℕ) (t : ℝ) :=
    ∃ A B, D≤A ∧ A<B ∧ B≤X ∧ B≤2*A ∧ outsize n b L A B t

theorem plain_join (n b L : ℕ) (h₁ : A≤B) (h₂ : B≤X) :
    plain n b L A B + plain n b L B X = plain n b L A X := by
  rw [plain,plain,plain,sum_filter,sum_filter,sum_filter,sum_Ioc_consecutive _ h₁ h₂]

theorem bin_small (h : A≤B) (hh : ¬outsize n b L A B t) :
    -plain n b L A B ≤ t*cleanCount n b L*(2+(potential n B-potential n A)) := by
  unfold outsize at hh
  rw [plain_gap,← rate_diff n h]
  unfold expected at hh ⊢
  push Not at hh
  linarith only [hh]

theorem cascade_small (ht : 0≤t) (hyp : ¬cascade n b L D X t)
    (hd : D≤ s) (hs : s≤X) (hj : s≤2^j*D) :
    -plain n b L D s ≤ t*cleanCount n b L*(2*j+(potential n s-potential n D)) := by
  have hu := mul_nonneg ht (show 0≤cleanCount n b L by unfold cleanCount;positivity)
  induction j generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at hj
    have he := le_antisymm hd hj
    subst s
    simp [plain]
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj
    have hh := Nat.le_mul_of_pos_left D (show 0<2^j by positivity)
    rcases le_or_gt s (2^j*D) with he|he
    · apply (ih hd hs he).trans
      apply mul_le_mul_of_nonneg_left _ hu
      push_cast;linarith
    have hb := ih hh (he.le.trans hs) le_rfl
    have hn := bin_small he.le (show ¬outsize n b L (2^j*D) s t from
      fun h => hyp ⟨_,_,hh,he,hs,hj,h⟩)
    rw [← plain_join n b L hh he.le,Nat.cast_succ]
    linarith only [hb,hn]

theorem cascade_bound (ht : 0≤t) (hyp : ¬cascade n b L D X t)
    (h₁ : 0<D) (hd : D≤ s) (hs : s≤X) :
    -plain n b L D s ≤ t*cleanCount n b L*(2*((Nat.log 2 X:ℝ)+1)+potential n X) := by
  have hh : s≤2^(Nat.log 2 X+1)*D :=
    hs.trans ((Nat.lt_pow_succ_log_self (by decide : 1<2) X).le.trans
      (Nat.le_mul_of_pos_right _ h₁))
  apply (cascade_small ht hyp hd hs hh).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht (by unfold cleanCount;positivity))
  rw [Nat.cast_succ]
  have hg : 0≤potential n D := sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (by positivity)
  have hp : potential n s≤potential n X := sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc le_rfl hs) (fun _ _ _ => div_nonneg (abs_nonneg _) (by positivity))
  linarith

end
end A262954.LogMean

