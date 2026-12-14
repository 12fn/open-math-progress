import R3k
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

variable {S T : Finset ℕ} {f : ℕ → ℝ} {m U : ℝ} {p N : ℕ}
variable {d e : Finset ℕ} {n : ℕ}

theorem log_huge (h : 100000*D ≤ Real.log N) : 3100000 ≤ Real.log N := by
  linarith [D_ge]

theorem N_large (hn : 0 < N) (h : 100000*D ≤ Real.log N) : 3100000 ≤ N := by
  have he : (3100000:ℝ) ≤ N := (log_huge h).trans (log_le_num hn)
  exact_mod_cast he

theorem log_log {z : ℝ} (hz : 0 < z) : Real.log z ≤ z/10000 + 13 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < z/10000 by positivity)
  rw [Real.log_div hz.ne' (by norm_num)] at h
  have hl := Real.log_le_log (show (0:ℝ) < 10000 by norm_num)
    (show (10000:ℝ) ≤ 2^14 by norm_num)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  linarith [Real.log_two_lt_d9]

theorem R_small (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    3 * R N ≤ 0.0005 * Real.log N := by
  have hs : primes 2 = ∅ := by
    ext p
    simp only [mem_primes,notMem_empty,iff_false]
    omega
  have hl : R 2 = 0 := by simp [R,hs]
  have he : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh := R_bound (show 0 < 2 by decide) (by simpa using he)
    (show 2 ≤ N by have := N_large hn hz; omega)
  rw [Nat.cast_ofNat,hl] at hh
  have ht : 2*C/Real.log 2 ≤ 4*C := by
    rw [div_le_iff₀ he]
    nlinarith [C_ge,Real.log_two_gt_d9]
  have hi : -1 ≤ Real.log (Real.log 2) := by
    have ha := Real.log_le_log (by norm_num : (0:ℝ)<1/2)
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at ha
    linarith [Real.log_two_lt_d9]
  have hj := log_log (by linarith [log_huge hz] : 0 < Real.log N)
  unfold D at hz
  linarith only [hi,hj,ht,hh,hz,C_ge]


theorem B_pos (N : ℕ) : 0 < B N := zero_lt_one.trans_le (B_ge N)

theorem B_log (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    Real.log (B N) ≤ 0.0005 * Real.log N := by
  apply le_trans _ (R_small hn hz)
  rw [B_prod,Real.log_prod (fun p h => by linarith [odds_pos h]),R,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hi := Real.log_le_sub_one_of_pos (show 0 < 1 + odds p by linarith [odds_pos hp])
  have he := mul_le_mul_of_nonneg_left (odds_le hp) (g_range hp).1.le
  linarith only [g_mul_odds hp,hi,he]

def error (N : ℕ) := Real.exp (8.02 * Real.log N) * B N ^ 20

theorem error_pos (N : ℕ) : 0 < error N := by
  have := B_pos N
  unfold error
  positivity

theorem error_bound {H : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) :
    100000 * B N * error N ≤ H := by
  apply le_trans _ hh
  have hb := B_pos N
  unfold error
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hb.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,Nat.cast_ofNat]
  linarith only [B_log hn hz,log_huge hz,
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 100000 by norm_num)]


theorem size_nn (d : Finset ℕ) : 0 ≤ size d := by unfold size; positivity

theorem size_sum (N : ℕ) :
    ∑ d ∈ (primes N).powerset, size d / Real.exp (height d) ≤ B N ^ 10 := by
  let z := fun p : ℕ => 20 / Real.exp (Real.log p)
  have he : ∑ d ∈ (primes N).powerset, size d / Real.exp (height d) =
      ∏ p ∈ primes N, (1+z p) := by
    rw [prod_one_add]
    refine sum_congr rfl fun d _ => ?_
    rw [size,height,Real.exp_sum]
    unfold z
    rw [prod_div_distrib,prod_const]
  rw [he,B_prod,← prod_pow]
  refine prod_le_prod (fun p _ => by unfold z; positivity) fun p hp => ?_
  have ha := one_add_mul_le_pow (show -2 ≤ odds p by linarith [odds_pos hp]) 10
  rw [Nat.cast_ofNat] at ha
  apply le_trans _ ha
  have hm : g p ≤ odds p := by
    linarith only [g_mul_odds hp,mul_pos (g_range hp).1 (odds_pos hp)]
  unfold z
  rw [Real.exp_log (by exact_mod_cast (mem_primes.mp hp).1.pos)]
  unfold g at hm
  simp only [div_eq_mul_inv] at hm ⊢
  linarith

theorem cost_nn (S : Finset ℕ) (w : Weight) : 0 ≤ cost S w :=
  sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (size_nn d)

theorem cost_bound {w : Weight} {u W : ℝ} (hs : S ⊆ primes N)
    (hw : 0 ≤ W) (hb : ∀ d ∈ S.powerset, |w d| ≤ W)
    (hc : ∀ d ∈ S.powerset, u < height d → w d = 0) :
    cost S w ≤ W * Real.exp u * B N ^ 10 := by
  have ha : ∑ d ∈ S.powerset, size d / Real.exp (height d) ≤ B N ^ 10 := by
    apply le_trans _ (size_sum N)
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs)
      fun d _ _ => div_nonneg (size_nn d) (Real.exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rcases le_or_gt (height d) u with h|h
  · rw [← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
    have hi := mul_le_mul (hb d hd) (Real.exp_le_exp.mpr h) (Real.exp_pos _).le hw
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hi (size_nn d)
  · rw [hc d hd h,abs_zero,zero_mul]
    exact mul_nonneg (by positivity) (div_nonneg (size_nn d) (Real.exp_pos _).le)


theorem cost_square {w : Weight} {u W : ℝ} (hs : S ⊆ primes N)
    (hw : 0 ≤ W) (hb : ∀ d ∈ S.powerset, |w d| ≤ W)
    (hc : ∀ d ∈ S.powerset, u < height d → w d = 0) :
    cost S w ^ 2 ≤ W^2 * Real.exp (2*u) * B N ^ 20 := by
  apply le_trans (pow_le_pow_left₀ (cost_nn ..) (cost_bound hs hw hb hc) 2)
  rw [two_mul,Real.exp_add]
  exact le_of_eq (by ring)

theorem first_square (N : ℕ) (w : Weight) :
    first (primes N) w ^ 2 ≤ B N * second (primes N) w := by
  let P := (primes N).powerset
  let t (s : Finset ℕ) := Real.sqrt (mass s)
  have he (s : Finset ℕ) (hs : s ∈ P) : t s ^ 2 = mass s :=
    Real.sq_sqrt (mpos hs).le
  have h := sum_mul_sq_le_sq_mul_sq P t (fun s => t s*w s)
  have h₁ : ∑ s ∈ P, t s * (t s * w s) = first (primes N) w := by
    refine sum_congr rfl fun s hs => ?_
    rw [← mul_assoc,← sq,he s hs]
  have h₂ : ∑ s ∈ P, (t s*w s)^2 = second (primes N) w := by
    refine sum_congr rfl fun s hs => ?_
    rw [mul_pow,he s hs]
  rw [h₁,h₂,sum_congr rfl he] at h
  exact h

end
end SplitSieve

end A262954
