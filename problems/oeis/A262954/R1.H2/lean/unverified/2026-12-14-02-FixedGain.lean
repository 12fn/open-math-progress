import FixedFuel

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

structure Season (Z k : ℕ) : Prop where
  index : 13≤k
  primes : 49+2*SplitSieve.surplus≤log Z
  size : (k:ℝ)*(160*12^(2*k+9)+1)≤log Z

def abnormal (Z k n : ℕ) := 1/(2*(k:ℝ)) ≤ drift (fixed Z k) n

def yieldAt (Z k n : ℕ) := log Z/k * reserve n (Z^16)

theorem Season.log_pos (h : Season Z k) : 7≤log Z := by
  linarith only [h.primes,SplitSieve.surplus_nn]

theorem Season.fuel (h : Season Z k) (hz : 0<Z) (hn : ¬abnormal Z k n) :
    1/(2*(k:ℝ)) ≤ LogMean.fuel n (fixed Z k) := by
  have hh := fixed_bias hz h.index h.primes n
  unfold abnormal at hn
  rw [show (1:ℝ)/(2*k)=1/k/2 by ring] at hn ⊢
  linarith

theorem Season.reserve (h : Season Z k) : 160*12^(2*k+9)+1 ≤ log Z/k := by
  have hk : 0<k := lt_of_lt_of_le (by decide) h.index
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h.size

theorem Season.revenue (h : Season Z k) (e : Choice n Z k) (hn : ¬abnormal Z k n) :
    yieldAt Z k n + 1 ≤ revenue (unram n) (origin n Z*Z^40) (origin n Z*Z^32)
      (origin n Z*Z^8) := by
  have hz := e.pos
  have ht := lt_of_lt_of_le (pow_pos hz 8) (origin_min e (by have := h.index;omega))
  have hg := (standard ht hz).revenue_bound (fixed_spec e h.index) hz h.log_pos (origin_cap e) n
  apply le_trans _ hg
  have hl : log (↑(origin n Z * Z^40:ℕ))-log (↑(origin n Z * Z^32:ℕ))=8*log Z := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast;ring
  rw [hl,yieldAt]
  have hp : 0≤log Z := by linarith [h.log_pos]
  have hh := mul_le_mul_of_nonneg_left (h.fuel hz hn)
    (show 0≤2/3*(8*log Z) by positivity)
  have hd : 0≤log Z/k := by positivity
  rw [show 2/3*(8*log Z)*(1/(2*k))=8/3*(log Z/k) by ring] at hh
  have hu : log Z/k+1≤2/3*(8*log Z)*LogMean.fuel n (fixed Z k)-160*12^(2*k+9) := by
    linarith only [hh,h.reserve,hd]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (reserve_nn _ _))
  linarith only [reserve_one (pow_pos hz 16) n]

end
end A262954.LogMean

