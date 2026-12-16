import StackIncome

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

variable {K C E F : ℕ}

theorem channel.pressure (c : channel n Z k u) (hu : 0<u)
    (ha : 160*12^(2*k+9)+1 ≤ log Z*u) (e : Choice n Z k) (h : Season Z k)
    (hb : b≤Z^(k+1)) (hp : pressed n b (Z^(k+1))) : pressureAt n Z k b u := by
  have hk := h.index
  have hd := origin_gt e hk
  have ht := (Nat.zero_le _).trans_lt hd
  have hz' : 1<Z := by have := e.lo;omega
  have hw := standard ht e.pos
  have hh := lt_mul_of_one_lt_right ht (one_lt_pow₀ hz' (by decide : 40≠0))
  obtain ⟨s,hs,hx,he⟩ := hw.pull hd hh n b (Z^(k+1))
  have hc := mul_le_mul_of_nonneg_left (c.income e h ha) (clean_pos e hk b).le
  have hg := (abs_le.mp ((far_diff e hw (small_end e hk) b (Z^(k+1)) _).trans
    (short_small e hk b))).1
  have hj := hp _ _ _ _ hw
  have hl := clean_loss_small e (by omega) hb
  have hv : 0<log Z := by linarith only [h.log_pos]
  refine ⟨s,hs,hx,?_⟩
  rw [std_incline ht e.pos] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0<128*(log Z)^2)
  rw [show ∀ t : ℝ,128*(log Z)^2 * -(t/(128*log Z)) = -(log Z*t)
    from fun t => by field_simp]
  linarith only [hc,hg,hj,hl,he,(clean_pos e hk b).le,
    mul_nonneg (mul_nonneg (mul_nonneg hv.le (clean_pos e hk b).le) (reserve_nn n (Z^16))) hu.le]


def minimumRate (Z k : ℕ) := (160*12^(2*k+9)+1:ℝ)/log Z
def disturbance (n Z k : ℕ) :=
    anomaly n Z k 0 (minimumRate Z k) ∨ anomaly n Z k (Z^(k+1)) (minimumRate Z k)

theorem Season.min_pos (h : Season Z k) : 0< minimumRate Z k := by
  have hp : 0<log Z := by linarith only [h.log_pos]
  unfold minimumRate
  positivity

theorem channel.disturb (e : Choice n Z k) (h : Season Z k) (hf : ¬GoalAt n)
    (c : channel n Z k (minimumRate Z k)) : disturbance n Z k := by
  have hp : 0<log Z := by linarith only [h.log_pos]
  have ha : 160*12^(2*k+9)+1 ≤ log Z*minimumRate Z k := by
    rw [minimumRate,mul_div_cancel₀ _ hp.ne']
  have hh : (4*Z^(k+1))^4≤n := by
    have hi := e.height
    rw [← mul_assoc,show (2:ℕ)*2=4 by decide] at hi;omega
  rcases forced_clean hf hh with he|he
  · exact .inl ((c.pressure h.min_pos ha e h (by omega) he).anomaly e h h.min_pos)
  exact .inr ((c.pressure h.min_pos ha e h le_rfl he).anomaly e h h.min_pos)

end
end A262954.LogMean

