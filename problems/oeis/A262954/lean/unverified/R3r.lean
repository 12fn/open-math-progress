import R3q
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

theorem Q_odds (N : ℕ) :
    ∑ p ∈ primes N, odds p * Real.log p ≤ Real.log N + C := by
  by_cases h : N=0
  · have he : primes N = ∅ := by
      ext p
      simp only [mem_primes,notMem_empty,iff_false]
      exact fun ht => (Nat.not_lt_of_ge ht.2.2) (h.symm ▸ ht.1.pos)
    rw [he,sum_empty,h,Nat.cast_zero,Real.log_zero]
    linarith [C_ge]
  · apply le_trans (odds_sum (Nat.pos_of_ne_zero h))
    unfold C
    linarith

theorem integrated_prefix (N : ℕ) (v : ℝ) :
    ∑ p ∈ primes N, odds p * Real.log p * max (v-Real.log p) 0 ≤ v^2/2+C*v+C^2/2 := by
  let w := fun p : ℕ => odds p * Real.log p
  let Y := min N ⌊Real.exp v⌋₊
  have he : ∑ p ∈ primes N, odds p * Real.log p * max (v-Real.log p) 0 =
      ∑ p ∈ primes Y, w p * (v-Real.log p) := by
    change _ = ∑ p ∈ primes (min N ⌊Real.exp v⌋₊), w p * (v-Real.log p)
    rw [← logPrimes_eq,logPrimes,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    next h => rw [max_eq_left (by linarith)]
    next h => rw [max_eq_right (by linarith),mul_zero]
  rw [he]
  have h : ∑ p ∈ primes Y, w p * (v-Real.log p) ≤
      (∑ p ∈ primes Y, w p)*(v+C) - ∑ p ∈ primes Y, w p * (∑ q ∈ primes p, w q) := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (by unfold w; linarith [Q_odds p]) (mul_nonneg (odds_pos hp).le (log_nn hp))
  linarith only [h,prefix_sum (w:=w) Y,sq_nonneg ((∑ p ∈ primes Y,w p)-(v+C)),
    sum_nonneg (s:=primes Y) (fun p _ => sq_nonneg (w p))]


theorem ramp_shift (u : ℝ) (d : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    max (u-(height d+t)) 0 = max (ramp u d-t) 0 := by
  unfold ramp
  rcases le_total (height d) u with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),sub_add_eq_sub_sub]
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (by linarith),
      max_eq_right (by linarith)]

theorem ramp_moment (N : ℕ) (u : ℝ) :
    (u-C)*A N u ≤ 1.5*second (primes N) (ramp u) + C^2/2*B N := by
  let f := fun t => max (u-t) 0
  let w := fun p : ℕ => odds p * Real.log p
  have h : ∑ d ∈ (primes N).powerset, mass d * (height d * f (height d)) ≤
      ∑ p ∈ primes N, w p * ∑ d ∈ (primes N).powerset, mass d * f (height d+Real.log p) := by
    rw [primesum]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (odds_pos hp).le (log_nn hp))
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset ..))
      fun d hd _ => mul_nonneg (mpos hd).le (le_max_right ..)
  have he : ∑ d ∈ (primes N).powerset, mass d * (height d * f (height d)) =
      u*A N u - second (primes N) (ramp u) := by
    rw [A,mul_sum,second,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold f ramp
    rcases le_total (height d) u with hu|hu
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  rw [he] at h
  simp only [mul_sum] at h
  rw [sum_comm] at h
  have hi : u*A N u - second (primes N) (ramp u) ≤
      second (primes N) (ramp u)/2 + C*A N u + C^2/2*B N := by
    apply h.trans
    rw [second,sum_div,A,mul_sum,B,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have ht := mul_le_mul_of_nonneg_left (integrated_prefix N (ramp u d)) (mpos hd).le
    rw [mul_sum] at ht
    refine le_trans ?_ (ht.trans (le_of_eq (by ring)))
    refine sum_le_sum fun p hp => ?_
    unfold f w
    rw [ramp_shift u d (log_nn hp)]
    exact le_of_eq (by ring)
  linarith only [hi]


theorem A_base (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    0.249*B N*Real.log N ≤ A N (Real.log N) := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have h := A_quad hn hp (by linarith [D_ge] : D < Real.log N) (by linarith [D_ge])
  have hi : (0.999*Real.log N)^2 ≤ (Real.log N-D)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [D_ge]) 2
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,mul_le_mul_of_nonneg_left hi (B_pos N).le,
    mul_nonneg (B_pos N).le (sq_nonneg (Real.log N))]

theorem A_pos (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    0 < A N (Real.log N) := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have hb := B_pos N
  exact lt_of_lt_of_le (by positivity) (A_base hn hz)

theorem ramp_lower (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    0.666*Real.log N*A N (Real.log N) ≤ second (primes N) (ramp (Real.log N)) := by
  have ha := A_pos hn hz
  have hb := B_pos N
  have hp : 0 < Real.log N := by linarith [D_ge]
  have h₁ : C ≤ 0.00001 * Real.log N := by unfold D at hz; linarith
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [C_ge]) h₁ 2) hb.le
  have h₃ := mul_le_mul_of_nonneg_right (A_base hn hz) hp.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ ha.le
  linarith only [h₂,h₃,h₄,mul_pos hp ha,ramp_moment N (Real.log N)]

end
end SplitSieve

end A262954
