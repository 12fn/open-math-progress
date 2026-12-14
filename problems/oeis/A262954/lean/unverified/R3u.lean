import R3t
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

theorem ramp_raw (n N H : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (H:ℝ)*second (primes N) (ramp u) ≤
      (live n N H).card * A N u^2 + H*penaltySum N u +
      (1+4*((primes N).card:ℝ))*budget N u := by
  have h := (abs_le.mp ((approx_F n (Subset.refl (primes N)) (ramp u)).2 (phase n) 2 H
    fun _ hq => prime_odd hq)).1
  have hi (p : ℕ) (hp : p ∈ primes N) :
      (∑ i ∈ range H, I n p (point n i)*F n (primes N) (ramp u) (point n i)^2) ≤
        (H:ℝ)*(g p*second ((primes N).erase p) (diffW p (ramp u)))+4*budget N u := by
    have he := (abs_le.mp ((approx_F_internal n hp (ramp u)).2 (phase n) 2 H
      fun _ hq => prime_odd hq)).2
    unfold point
    linarith only [he,cost_diff_ramp hu hp]
  change -(cost (primes N) (ramp u)^2) ≤
    (∑ i ∈ range H, F n (primes N) (ramp u) (point n i)^2) - _ at h
  have ht := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  change _ ≤ (H:ℝ)*penaltySum N u + _ at ht
  change _ ≤ (live n N H).card * first (primes N) (ramp u)^2 + _ + _
  linarith only [h,sample_lower n N H (ramp u),ht,cost_ramp (N:=N) hu]

theorem budget_bound (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    (1+4*((primes N).card:ℝ))*budget N (Real.log N) ≤
      0.001*H*Real.log N*A N (Real.log N) := by
  have hb := B_pos N
  have ha : (1+4*((primes N).card:ℝ)) ≤ 5*N := by
    have : ((primes N).card:ℝ) ≤ N := by exact_mod_cast primes_card N
    linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
  have he : 25000 * N * Real.exp (2*Real.log N) * B N^20 ≤ H := by
    have hp : 0 < (N:ℝ) := by exact_mod_cast hn
    apply le_trans _ hh
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hp.ne',
      Real.log_exp, Real.log_pow, Nat.cast_ofNat]
    linarith only [log_huge hz,B_log hn hz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<25000)]
  have hf := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.log N))
  have ht := mul_le_mul_of_nonneg_left (A_base hn hz)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)))
  have hi := mul_le_mul_of_nonneg_right (B_ge N)
    (show 0 ≤ (H:ℝ)*(Real.log N)^2 by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right ha (budget_nonneg ..))
  unfold budget
  linarith only [hf,ht,hi,show 0 ≤ (H:ℝ)*(Real.log N)^2 by positivity]


theorem live_high (n : ℕ) (hn : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    0.09 * H ≤ (live n N H).card * B N := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hp : 0 < Real.log N := by linarith [D_ge]
  have h₁ := mul_le_mul_of_nonneg_left (main_margin hn hz) (Nat.cast_nonneg (α:=ℝ) H)
  have h₂ := ramp_raw n N H hp.le
  have h₃ := budget_bound hn ht hh
  have h₄ : 0.048 * H * Real.log N ≤ (live n N H).card * A N (Real.log N) := by
    apply le_of_mul_le_mul_right _ (A_pos hn ht)
    linarith only [h₁,h₂,h₃]
  have he : A N (Real.log N) ≤ 0.51 * Real.log N * B N := by
    have hm := mul_le_mul (by unfold D at hz; linarith [C_ge] :
      Real.log N+C ≤ 1.02 * Real.log N) (G_le N (Real.log N))
      (zero_le_one.trans (G_ge hp.le N)) (by positivity)
    linarith only [hm,A_z hn]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₄,mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α:=ℝ) (live n N H).card),mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) hp.le]


theorem log_odds_range (hp : p ∈ primes N) :
    g p ≤ Real.log (1+odds p) ∧ Real.log (1+odds p) ≤ odds p := by
  have ht : 0 < 1+odds p := by linarith [odds_pos hp]
  have he : (1+odds p)⁻¹ = 1-g p := by
    apply inv_eq_of_mul_eq_one_right
    linarith only [g_mul_odds hp]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv,he] at hl
  constructor <;> linarith only [hl,Real.log_le_sub_one_of_pos ht]

theorem B_ratio_log {Y : ℕ} (hy : 0 < Y) (hl : 0 < Real.log Y) (hn : Y ≤ N) :
    Real.log (B N) - Real.log (B Y) ≤
      Real.log (Real.log N) - Real.log (Real.log Y) + 4*C/Real.log Y := by
  have hsub := primes_mono hn
  have h₁ : Real.log (B N) - Real.log (B Y) - (R N-R Y) ≤ 2*C/Real.log Y := by
    rw [B_prod,B_prod,Real.log_prod (fun p hp => by linarith [odds_pos hp]),
       Real.log_prod (fun p hp => by linarith [odds_pos hp]),R,R,
       ← sum_sdiff_eq_sub hsub,← sum_sdiff_eq_sub hsub,← sum_sub_distrib,le_div_iff₀ hl,sum_mul]
    let d (p : ℕ) := odds p * Real.log p - g p * Real.log p
    have hh (p : ℕ) (hp : p ∈ primes N) : 0 ≤ d p := by
      unfold d
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        ((log_odds_range hp).1.trans (log_odds_range hp).2) (log_nn hp))
    have ht : ∑ p ∈ primes N, d p ≤ 2*C := by
      unfold d
      rw [sum_sub_distrib]
      have he := (Q_bounds (hy.trans_le hn)).1
      unfold Q at he
      linarith only [Q_odds N,he]
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=primes N) (t:=primes Y))
      (fun p hp _ => hh p hp)).trans ht)
    refine sum_le_sum fun p hp => ?_
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    have hu : Y ≤ p := le_of_not_ge fun h => hb
      (mem_primes.mpr ⟨(mem_primes.mp ha).1,(mem_primes.mp ha).2.1,h⟩)
    unfold d
    rw [← sub_mul]
    exact mul_le_mul (sub_le_sub (log_odds_range ha).2 le_rfl)
      (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hu))
      hl.le (sub_nonneg.mpr ((log_odds_range ha).1.trans (log_odds_range ha).2))
  have he : 4*C/Real.log Y = 2*C/Real.log Y + 2*C/Real.log Y := by ring
  linarith only [he,h₁,R_bound hy hl hn]


theorem B_logarithmic (hn : 2 ≤ N) : B N ≤ Real.exp (9*C)*Real.log N := by
  have ht : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp := Real.log_pos (by exact_mod_cast (show 1 < N from hn) : (1:ℝ) < N)
  have he := B_ratio_log (by decide : 0 < 2) (by simpa using ht) hn
  have hs : primes 2 = ∅ := by
    ext p
    simp only [mem_primes,notMem_empty,iff_false]
    omega
  have hb : B 2 = 1 := by simp [B_prod,hs]
  rw [hb,Real.log_one,Nat.cast_ofNat] at he
  have hh : 4*C/Real.log 2 ≤ 8*C := by
    rw [div_le_iff₀ ht]
    nlinarith [C_ge,Real.log_two_gt_d9]
  have hi : -1 ≤ Real.log (Real.log 2) := by
    have ha := Real.log_le_log (by norm_num : (0:ℝ)<1/2)
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at ha
    linarith [Real.log_two_lt_d9]
  rw [← Real.log_le_log_iff (B_pos N) (by positivity),
    Real.log_mul (by positivity) hp.ne',Real.log_exp]
  linarith only [hh,hi,he,C_ge]

end
end SplitSieve

end A262954
