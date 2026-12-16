import StackBands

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

def channel (n Z k : ℕ) (u : ℝ) :=
    u * reserve n (Z^16) ≤ bulk (unram n) (origin n Z*Z^8) (origin n Z*Z^32)

theorem origin_left (e : Choice n Z k) (hk : 13≤k) :
    origin n Z*Z^8 ≤ Z^(2*k-7) := by
  have hz := e.pos
  apply Nat.le_of_mul_le_mul_right _ (show 0<Z^12 by positivity)
  rw [mul_assoc,← pow_add,← pow_add,show 2*k-7+12=2*k+5 by omega]
  exact origin_max e

theorem origin_right (e : Choice n Z k) (hk : 13≤k) :
    Z^(2*k+16) ≤ origin n Z*Z^32 := by
  have hz := e.pos
  have ht : Z^(2*k-16)≤origin n Z := by
    rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add,show 2*k-16+20=2*k+4 by omega]
    exact e.sqrt
  apply le_trans _ (Nat.mul_le_mul_right _ ht)
  rw [← pow_add,show 2*k-16+32=2*k+16 by omega]

theorem Layers.middle (e : Choice n Z k) (hk : 13≤k)
    (h : Layers n Z (2*k+25) i j u) (hi : 2*k-7≤ i) (hj : j≤2*k) :
    channel n Z k u := by
  have hz : 1<Z := by have := e.lo;omega
  have ha := (origin_left e hk).trans (Nat.pow_le_pow_right e.pos hi)
  have hb := (Nat.pow_le_pow_right e.pos (Nat.add_le_add_right hj 16)).trans (origin_right e hk)
  exact (h.lower hz (by omega)).trans (bulk_expand ha hb n)

theorem channel.income (e : Choice n Z k) (h : Season Z k) (c : channel n Z k u)
    (hu : 160*12^(2*k+9)+1 ≤ log Z*u) :
    2*log Z*u*reserve n (Z^16)+2 ≤
    revenue (unram n) (origin n Z*Z^40) (origin n Z*Z^32) (origin n Z*Z^8) := by
  have hz := e.pos
  have ht := (Nat.zero_le _).trans_lt (origin_gt e h.index)
  have hp : 0≤log Z := by linarith only [h.log_pos]
  have hl : log (↑(origin n Z * Z^40:ℕ))-log (↑(origin n Z * Z^32:ℕ))=8*log Z := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast;ring
  rw [revenue,hl]
  have ha := mul_le_mul_of_nonneg_left c (show (0:ℝ)≤2/3*(8*log Z) by positivity)
  have hh := reserve_power hz h.log_pos (origin_cap e) n
  have hd : 2*log Z*u+2 ≤ 2/3*(8*log Z)*u-160*12^(2*k+9) := by
    linarith only [hu,show (0:ℝ)≤12^(2*k+9) by positivity]
  change _ ≤ _ - 160*reserve n (origin n Z*Z^40)
  linarith only [mul_le_mul_of_nonneg_right hd (reserve_nn n (Z^16)),ha,hh,
    reserve_one (pow_pos hz 16) n]

end
end A262954.LogMean

