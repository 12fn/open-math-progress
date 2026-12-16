import ShortCost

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

def distal (n Z k b : ℕ) :=
    far n b (Z^(k+1)) (origin n Z*Z^40) (origin n Z*Z^32)
      (origin n Z*Z^8) (origin n Z) (Z^(k-6)) ≤
      -(cleanCount n b (Z^(k+1))*yieldAt Z k n/2)

theorem yield_one (e : Choice n Z k) (h : Season Z k) : 1≤yieldAt Z k n := by
  have hh : 1≤log Z/k := by
    linarith only [h.reserve,show 0≤(160:ℝ)*12^(2*k+9) by positivity]
  exact one_le_mul_of_one_le_of_one_le hh (reserve_one (pow_pos e.pos 16) n)

theorem small_end (e : Choice n Z k) (hk : 13≤k) :
    origin n Z*Z^40 ≤ 8*n+1 := by
  have ht := lt_of_lt_of_le (pow_pos e.pos 8) (origin_min e (by omega))
  exact (Nat.le_mul_of_pos_right _ ht).trans (origin_near e (by omega)).1

theorem fallen.far (e : Choice n Z k) (h : Season Z k) (hf : fallen n Z k b) :
    distal n Z k b := by
  have hk := h.index
  have ht := lt_of_lt_of_le (pow_pos e.pos 8) (origin_min e (by omega))
  have hh := abs_le.mp ((far_diff e (standard ht e.pos) (small_end e hk) b (Z^(k+1)) _).trans
    (short_small e hk b))
  unfold distal
  unfold fallen at hf
  linarith only [hh,hf,mul_le_mul_of_nonneg_left (yield_one e h)
    (clean_pos e hk b).le]

theorem far_test (h : Season Z k) (e : Choice n Z k) (hf : ¬GoalAt n) :
    abnormal Z k n ∨ distal n Z k 0 ∨ distal n Z k (Z^(k+1)) :=
  (forced_fixed h e hf).imp_right fun hh => hh.imp (fallen.far e h) (fallen.far e h)

end
end A262954.LogMean

