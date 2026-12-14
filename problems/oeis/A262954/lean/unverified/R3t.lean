import R3s
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

theorem diff_ramp (u : ℝ) (hp : p ∈ primes N) (hd : d ∈ ((primes N).erase p).powerset) :
    diffW p (ramp u) d = min (ramp u d) (Real.log p) := by
  have ha : p ∉ d := fun h => notMem_erase p _ (mem_powerset.mp hd h)
  have hb : height (insert p d) = height d + Real.log p := by
    rw [height,height,sum_insert ha,add_comm]
  unfold diffW
  rw [show ramp u (insert p d) = max (u-height (insert p d)) 0 by rfl,hb,ramp_shift u d (log_nn hp)]
  rcases le_total (ramp u d) (Real.log p) with h|h
  · rw [min_eq_left h,max_eq_right (by linarith),sub_zero]
  · rw [min_eq_right h,max_eq_left (by linarith)]
    ring

def penaltySum (N : ℕ) (u : ℝ) :=
  ∑ p ∈ primes N, g p * second ((primes N).erase p) (diffW p (ramp u))

theorem penaltySum_le (N : ℕ) (u : ℝ) :
    penaltySum N u ≤ ∑ d ∈ (primes N).powerset, mass d * penalty N (ramp u d) := by
  unfold penaltySum penalty second
  simp only [mul_sum]
  rw [sum_comm (s:=(primes N).powerset)]
  refine sum_le_sum fun p hp => ?_
  have hsub := powerset_mono.mpr (erase_subset p (primes N))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ =>
    mul_nonneg (mpos hd).le (mul_nonneg (g_range hp).1.le (sq_nonneg _))))
  refine sum_le_sum fun d hd => ?_
  rw [diff_ramp u hp hd,mul_left_comm (g p)]

theorem penaltySum_bound (hn : 0 < N) (hz : 2000000*D ≤ Real.log N) :
    penaltySum N (Real.log N) ≤
      0.67*Real.log N*A N (Real.log N) - 0.08*second (primes N) (ramp (Real.log N)) := by
  apply le_trans (penaltySum_le ..)
  rw [A,second,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  have h : ramp (Real.log N) d ≤ Real.log N :=
    max_le (sub_le_self _ (hpos hd)) (Real.log_nonneg (by exact_mod_cast hn))
  apply le_trans (mul_le_mul_of_nonneg_left (penalty_bound (v:=ramp (Real.log N) d) hn hz (le_max_right ..) h) (mpos hd).le)
  exact le_of_eq (by ring)


theorem A_upper (N : ℕ) (hn : 0 < N) : A N (Real.log N) ≤ B N*Real.log N := by
  rw [B,sum_mul]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
    (max_le (sub_le_self _ (hpos hd)) (Real.log_nonneg (by exact_mod_cast hn))) (mpos hd).le

theorem main_margin (hn : 0 < N) (hz : 2000000*D ≤ Real.log N) :
    penaltySum N (Real.log N) + 0.049*Real.log N*A N (Real.log N) ≤
      second (primes N) (ramp (Real.log N)) := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hp : 0 < Real.log N := by linarith [D_ge]
  linarith only [penaltySum_bound hn hz,ramp_lower hn ht,mul_pos hp (A_pos hn ht)]

def budget (N : ℕ) (u : ℝ) := u^2*Real.exp (2*u)*B N^20

theorem budget_nonneg (N : ℕ) (u : ℝ) : 0 ≤ budget N u := by
  unfold budget; positivity

theorem cost_ramp {u : ℝ} (hu : 0 ≤ u) :
    cost (primes N) (ramp u)^2 ≤ budget N u := by
  apply cost_square (Subset.refl (primes N)) hu
  · intro d hd
    rw [abs_of_nonneg (show 0 ≤ ramp u d from le_max_right ..)]
    exact max_le (sub_le_self _ (hpos hd)) hu
  · intro d _ hd
    exact max_eq_right (sub_nonpos.mpr hd.le)

theorem cost_diff_ramp {u : ℝ} (hu : 0 ≤ u) (hp : p ∈ primes N) :
    cost ((primes N).erase p) (diffW p (ramp u))^2 ≤ budget N u := by
  apply le_trans _ (cost_ramp hu)
  apply pow_le_pow_left₀ (cost_nn ..) _ 2
  have hsub := powerset_mono.mpr (erase_subset p (primes N))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
    mul_nonneg (abs_nonneg _) (size_nn d)))
  refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (size_nn d)
  have hh : 0 ≤ ramp u d := le_max_right ..
  rw [diff_ramp u hp hd,abs_of_nonneg (le_min hh (log_nn hp)),abs_of_nonneg hh]
  exact min_le_left ..

end
end SplitSieve

end A262954
