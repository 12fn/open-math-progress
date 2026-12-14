import R3r
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

def penalty (N : ℕ) (v : ℝ) :=
  ∑ p ∈ primes N, g p * min v (Real.log p)^2

theorem penalty_small {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ Real.log N / 10)
    (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    penalty N v ≤ 0.67 * Real.log N * v - 0.08*v^2 := by
  let t := Real.log N / 3
  have he (p : ℕ) (hp : p ∈ primes N) :
      g p * min v (Real.log p)^2 ≤
      (if Real.log p ≤ t then g p * Real.log p * v else 0) +
        g p * Real.log p * (0.3*v) := by
    have ha := (g_range hp).1
    have hl := log_nn hp
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul (min_le_right ..) (min_le_left ..) (le_min hv hl) hl) ha.le
    next h =>
      rw [zero_add,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha.le
      unfold t at h
      rw [min_eq_left (by linarith)]
      linarith only [mul_le_mul_of_nonneg_right
        (by linarith : v ≤ 0.3*Real.log p) hv]
  have ht := sum_le_sum he
  rw [sum_add_distrib,← sum_filter,← sum_mul,← sum_mul] at ht
  let Y := min N ⌊Real.exp t⌋₊
  have hi : Q Y ≤ t+C := by
    obtain ⟨hh,hl,_⟩ := floor_log hn (show 0 ≤ t by unfold t; linarith)
    exact (Q_bounds hh).2.trans (add_le_add hl le_rfl)
  rw [show (primes N).filter (fun p : ℕ => Real.log p ≤ t) = primes Y from logPrimes_eq ..] at ht
  apply le_trans ht
  change Q Y*v+Q N*(0.3*v) ≤ _
  have hh : C ≤ Real.log N/100000 := by unfold D at hz; linarith
  have hj := mul_le_mul_of_nonneg_right hi hv
  unfold t at hj
  linarith only [hj,mul_le_mul_of_nonneg_right (Q_bounds hn).2 hv,
    mul_le_mul_of_nonneg_right hu hv,mul_le_mul_of_nonneg_right hh hv,
    mul_nonneg (show 0 ≤ Real.log N by linarith) hv]


theorem log_three_half : Real.log (3/2) ≤ 0.41 := by
  have he := Real.log_le_log (by norm_num : (0:ℝ) < (3/2)^17)
    (by norm_num : (3/2:ℝ)^17 ≤ 2^10)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at he
  linarith [Real.log_two_lt_d9]

theorem log_tangent {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    (Real.log z-Real.log v)*v ≤ 2*z/3 - 0.59*v := by
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < z / ((3/2)*v))
  rw [Real.log_div hz.ne' (by positivity),Real.log_mul (by norm_num) hv.ne'] at he
  have ht : Real.log z - Real.log v + 0.59 ≤ z/((3/2)*v) := by
    linarith only [he,log_three_half]
  rw [le_div_iff₀ (by positivity)] at ht
  linarith only [ht]

theorem R_tangent {Y : ℕ} {v : ℝ} (hy : 0 < Y) (hY : Y ≤ N)
    (hh : 100000*D ≤ Real.log Y) (hv : 0 < v) (hl : v ≤ Real.log Y + 1) :
    (R N - R Y)*v ≤ 2*Real.log N/3 - 0.589*v := by
  have hp : 0 < Real.log Y := by linarith [D_ge]
  have ht : 0 < Real.log N := hp.trans_le (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hY))
  have he := Real.log_le_sub_one_of_pos (div_pos hv hp)
  rw [Real.log_div hv.ne' hp.ne'] at he
  have ha : v / Real.log Y ≤ 1.0001 := by
    rw [div_le_iff₀ hp]
    linarith [D_ge]
  have hb : 2*C / Real.log Y ≤ 0.0001 := by
    rw [div_le_iff₀ hp]
    unfold D at hh
    linarith [C_ge]
  have hc : R N - R Y ≤ Real.log (Real.log N)-Real.log v+0.001 := by
    linarith only [he,ha,hb,R_bound hy hp hY]
  linarith only [mul_le_mul_of_nonneg_right hc hv.le,log_tangent hv ht]


theorem penalty_split {Y : ℕ} {v : ℝ} (hv : 0 ≤ v) (hy : Y ≤ N) :
    penalty N v ≤ ∑ p ∈ primes Y, g p*(Real.log p)^2 + (R N-R Y)*v^2 := by
  rw [R,R,← sum_sdiff_eq_sub (primes_mono hy),sum_mul,penalty,
    ← sum_sdiff (primes_mono hy),add_comm]
  refine add_le_add (sum_le_sum fun p hp => ?_) (sum_le_sum fun p hp => ?_)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min hv (log_nn hp)) (min_le_right ..) 2) (g_range hp).1.le
  · have hi := (mem_sdiff.mp hp).1
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min hv (log_nn hi)) (min_le_left ..) 2) (g_range hi).1.le

theorem penalty_bound (hn : 0 < N) (hz : 2000000*D ≤ Real.log N)
    {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ Real.log N) :
    penalty N v ≤ 0.67 * Real.log N * v - 0.08*v^2 := by
  rcases le_total v (Real.log N/10) with hh|hh
  · exact penalty_small hv hh hn (by linarith [D_ge])
  let Y := min N ⌊Real.exp v⌋₊
  obtain ⟨hy,hl,hm⟩ := floor_log hn hv
  rw [min_eq_left hu] at hm
  have ht : 100000 * D ≤ Real.log Y := by unfold Y; linarith [D_ge]
  have hr := R_tangent hy (min_le_left ..) ht (by linarith [D_ge] : 0 < v) hm
  have hq := (Q_square hy ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hy)) hl 2) (by norm_num))
  apply le_trans (penalty_split hv (min_le_left N ⌊Real.exp v⌋₊))
  linarith only [hq,mul_le_mul_of_nonneg_right hr hv,sq_nonneg v,
    mul_nonneg (hv.trans hu) hv]

end
end SplitSieve

end A262954
