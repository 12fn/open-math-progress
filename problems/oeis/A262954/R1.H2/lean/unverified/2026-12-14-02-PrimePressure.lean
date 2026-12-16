import ExcessPrimes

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

theorem Ladder.revenue_bound (w : Ladder X A B Y)
    (hs : Strip S (Z^16) B A) (hz : 1≤Z) (hl : 7≤log Z) (hx : X≤Z^(16+j))
    (n : ℕ) :
    (2/3*(log X-log A)*fuel n S-160*12^j)*reserve n (Z^16) ≤
      revenue (unram n) X A B := by
  have ha := (w.pos.trans_le w.lo).trans_le w.mid
  have hh := log_le_log (show (0:ℝ)<A by positivity) (Nat.cast_le.mpr w.hi)
  rw [revenue,sub_mul,mul_assoc _ (fuel n S),mul_assoc 160]
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (hs.bulk_lower n)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hh))
  exact mul_le_mul_of_nonneg_left (reserve_power hz hl hx n) (by norm_num)

theorem pressed.primes (h : pressed n b L) (w : Ladder X A B Y)
    (hs : Strip S (Z^16) B A) (hz : 1≤Z) (hl : 7≤log Z) (hx : X≤Z^(16+j)) :
    cleanError n b L X A B Y ≤ cleanLoss n b L (X*Y) -
      cleanCount n b L * ((2/3*(log X-log A)*fuel n S-160*12^j)*reserve n (Z^16)) := by
  exact (h _ _ _ _ w).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (w.revenue_bound hs hz hl hx n) (by unfold cleanCount;positivity)) _)

theorem pressed.either (h : pressed n b L) (w : Ladder X A B Y)
    (hs : Strip S (Z^16) B A) (hz : 1≤Z) (hl : 7≤log Z) (hx : X≤Z^(16+j))
    (he : cleanLoss n b L (X*Y) ≤ cleanCount n b L) :
    (log X-log A)*fuel n S < 240*12^j + 3 ∨
    cleanError n b L X A B Y ≤ -cleanCount n b L := by
  rcases lt_or_ge ((log X-log A)*fuel n S) (240*12^j + 3) with ht|ht
  · exact .inl ht
  right
  have h₁ : 2≤(2/3*(log X-log A)*fuel n S-160*12^j : ℝ) := by linarith
  have h₂ := mul_le_mul h₁ (reserve_one (pow_pos hz 16) n) (by norm_num)
    (by linarith : 0≤(2/3*(log X-log A)*fuel n S-160*12^j : ℝ))
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (show 0≤cleanCount n b L by unfold cleanCount;positivity)
  linarith only [h₃,he,h.primes w hs hz hl hx]

end
end A262954.LogMean

