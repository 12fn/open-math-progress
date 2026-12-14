import W5
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem band_bound (g : Setup Y Z N) (n : ℕ) :
    ∑ p ∈ pool N (N^4), rate n p ≤ 1.39 := by
  apply (sum_le_sum (fun p hp => Progressions.rate_le (mem_filter.mp hp).1 n)).trans
  have h : N ≤ N^4 := Nat.le_self_pow (by decide) _
  have ht := g.log
  have hc : 2*C/Real.log N ≤ 0.00002 := by
    rw [div_le_iff₀ ht]
    have hz := g.large.log
    unfold D at hz; linarith
  change ∑ p ∈ pool N (N^4), SplitSieve.g p ≤ 1.39
  rw [Uniform.pool_sdiff, sum_sdiff_eq_sub (primes_mono h)]
  change R (N^4) - R N ≤ _
  have he := R_bound g.large.pos ht h
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat, show (4:ℝ) = 2^2 by norm_num,
    Real.log_mul (by norm_num) ht.ne',Real.log_pow, Nat.cast_ofNat] at he
  linarith only [he,hc,Real.log_two_lt_d9]

def penalty (n N i : ℕ) :=
  ∑ p ∈ pool N (N^4), price N ((↑(N^4:ℕ):ℝ)/p) * seen n i p

theorem penalty_nn (n N i : ℕ) : 0 ≤ penalty n N i :=
  sum_nonneg fun _ _ => mul_nonneg (le_max_left ..) (seen_nn ..)

theorem total_penalty (g : Setup Y Z N) (hw : (2*N^4)^4 ≤ n) :
    ∑ i ∈ clean n N (N^4), penalty n N i ≤
      5.22 * Real.log N * (↑(N^4:ℕ):ℝ) * volume n N := by
  unfold penalty
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h (p : ℕ) (hp : p ∈ pool N (N^4)) := upper_p g hw
    (self_prime (mem_filter.mp hp).1) (mem_pool.mp hp).2.2.2
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  have hh : 0 ≤ 3.75 * Real.log N * (↑(N^4:ℕ):ℝ) * volume n N := by
    have := g.log
    have := volume_pos n N
    positivity
  linarith only [mul_le_mul_of_nonneg_left (band_bound g n) hh,hh]

def selected (n N : ℕ) := {i ∈ clean n N (N^4) | penalty n N i < 5.7*Real.log N}

theorem many (g : Setup Y Z N) (hw : (2*N^4)^4 ≤ n) :
    0.03 * (↑(N^4:ℕ):ℝ) * volume n N ≤ (selected n N).card := by
  have h (i : ℕ) (_ : i ∈ clean n N (N^4)) :
      5.7 * Real.log N ≤ (if penalty n N i < 5.7*Real.log N then 5.7*Real.log N else 0) +
        penalty n N i := by split <;> linarith [penalty_nn n N i]
  have he := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_right _ g.log
  have hh := mul_le_mul_of_nonneg_right (lower g.large hw) g.log.le
  unfold selected
  have hpos := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N^4))
    (volume_pos n N).le) g.log.le
  linarith only [he,total_penalty g hw,hh,hpos]

end
end A262954.Weights
