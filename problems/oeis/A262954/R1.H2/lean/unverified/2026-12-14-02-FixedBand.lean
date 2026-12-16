import CenterLog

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

def fixed (Z k : ℕ) := pool (Z^(2*k-7)) (Z^(2*k))

theorem fixed_spec (e : Choice n Z k) (hk : 13≤k) :
    Strip (fixed Z k) (Z^16) (origin n Z * Z^8) (origin n Z * Z^32) := by
  have hz := e.pos
  have ht : Z^8<origin n Z := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by have := e.lo;omega : 1<Z) (by decide : 8<9))
    rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add]
    exact (Nat.pow_le_pow_right hz (by omega : 9+20≤2*k+4)).trans e.sqrt
  refine ⟨?_,fun p hp => (mem_pool.mp hp).1,?_,?_⟩
  · rw [show (16:ℕ)=8+8 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right ht (by positivity)
  · intro p hp
    apply le_trans _ (mem_pool.mp hp).2.2.2.le
    apply Nat.le_of_mul_le_mul_right _ (show 0<Z^12 by positivity)
    rw [mul_assoc,← pow_add,← pow_add,show 2*k-7+12=2*k+5 by omega]
    exact origin_max e
  intro p hp
  have hh : Z^(2*k) ≤ origin n Z*Z^16 := by
    have h : Z^(2*k-16)≤origin n Z := by
      rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add,show 2*k-16+20=2*k+4 by omega]
      exact e.sqrt
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    rw [← pow_add,show 2*k-16+16=2*k by omega]
  rw [show (32:ℕ)=16+16 by decide,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((mem_pool.mp hp).2.2.1.trans hh)

end
end A262954.LogMean

