import R4ca
open OMA.S_oeis_a262954
namespace A262954
namespace Explicit
open Finset Sift Bilinear LowFreq
open SplitSieve (live live_spec point padded pad_spec primes mem_primes modulus)
open RedLog (scale pool mem_pool pool_sub score model)
open A262954.Uniform (short short_mem roots)
open scoped Classical
noncomputable section
variable {p b n i j H X M q W A r m t : ℕ} {d S : Finset ℕ}

def halfTest (n i : ℕ) := ∑ d ∈ indices n,
  Straight.atDiv n i (modulus d) * Uniform.halfWeight (8*n+1) (modulus d)

theorem half_le (n i : ℕ) : halfTest n i ≤ score n 3 i := by
  rw [RedLog.score_eq,truncate]
  refine sum_le_sum fun d hd => ?_
  have hs := member hd
  have hv := Straight.mod_val (hs.trans (pool_sub ..))
  rw [actual n i hs,Uniform.halfWeight]
  split
  next h =>
    have he : (modulus d:ℝ) ≤ ↑(8*n+1:ℕ) := by exact_mod_cast (show modulus d ≤ 8*n+1 by omega)
    rw [heightGap,SplitSieve.ramp,Straight.mod_height (hs.trans (pool_sub ..)),
      RedLog.scale,max_eq_left (sub_nonneg.mpr (Real.log_le_log (by positivity) he))]
  next h =>
    rw [mul_zero,Straight.atDiv]
    split
    next ht =>
      have he := Nat.eq_of_dvd_of_lt_two_mul (SplitSieve.res_pos n i).ne' ht
        ((RedLog.residual_le n i).trans_lt (lt_of_not_ge h))
      have hh : DivSum.valid 1 (modulus d) :=
        .inl (by rw [← he]; unfold Sift.residual; omega)
      rw [DivSum.chi,if_pos hh,Int.cast_one,one_mul]
      exact (gap_bound hd).1
    simp

theorem half_miss (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : safe n r)
    (hc : clear n H r) (ht : t < H) : halfTest n (r+3*t) ≤ 0 :=
  (half_le ..).trans_eq (score_zero hn hr hs hc ht)

end
end Explicit


end A262954
