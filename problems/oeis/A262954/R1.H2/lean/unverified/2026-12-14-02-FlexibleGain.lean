import ClassFuel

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

def adequate (n Z k : ℕ) (u : ℝ) := 0<u ∧ u≤fuel n (fixed Z k) ∧
    160*12^(2*k+9)+1 ≤ log Z*u

def pressureAt (n Z k b : ℕ) (u : ℝ) := ∃ s, origin n Z≤ s ∧ s<origin n Z*Z^40 ∧
    plain n b (Z^(k+1)) (Z^(k-6)) s ≤
      -(cleanCount n b (Z^(k+1))*reserve n (Z^16)*u/(128*log Z))

theorem adequate.income (a : adequate n Z k u) (e : Choice n Z k) (h : Season Z k) :
    2*log Z*u*reserve n (Z^16)+2 ≤
    revenue (unram n) (origin n Z*Z^40) (origin n Z*Z^32) (origin n Z*Z^8) := by
  have hz := e.pos
  have ht := (Nat.zero_le _).trans_lt (origin_gt e h.index)
  have hg := (standard ht hz).revenue_bound (fixed_spec e h.index) hz h.log_pos (origin_cap e) n
  apply le_trans _ hg
  have hl : log (↑(origin n Z * Z^40:ℕ))-log (↑(origin n Z * Z^32:ℕ))=8*log Z := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast;ring
  rw [hl]
  have hp : 0≤log Z := by linarith only [h.log_pos]
  have hh := mul_le_mul_of_nonneg_left a.2.1 hp
  have hm : 0≤(12:ℝ)^(2*k+9) := by positivity
  have hu : 2*log Z*u+2≤2/3*(8*log Z)*fuel n (fixed Z k)-160*12^(2*k+9) := by
    linarith only [hh,a.2.2,hm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (reserve_nn _ _))
  linarith only [reserve_one (pow_pos hz 16) n]

theorem adequate.pressure (a : adequate n Z k u) (e : Choice n Z k) (h : Season Z k)
    (hb : b≤Z^(k+1)) (hp : pressed n b (Z^(k+1))) : pressureAt n Z k b u := by
  have hk := h.index
  have hd := origin_gt e hk
  have ht := (Nat.zero_le _).trans_lt hd
  have hz' : 1<Z := by have := e.lo;omega
  have hw := standard ht e.pos
  have hh := lt_mul_of_one_lt_right ht (one_lt_pow₀ hz' (by decide : 40≠0))
  obtain ⟨s,hs,hx,he⟩ := hw.pull hd hh n b (Z^(k+1))
  have hc := mul_le_mul_of_nonneg_left (a.income e h) (clean_pos e hk b).le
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
    mul_nonneg (mul_nonneg (mul_nonneg hv.le (clean_pos e hk b).le) (reserve_nn n (Z^16))) a.1.le]

end
end A262954.LogMean

