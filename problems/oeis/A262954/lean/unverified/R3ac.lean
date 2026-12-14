import R3ab
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def mask (n N i : ℕ) := 1 - ∑ p ∈ primes N, I n p (point n i)

def sqRamp (n N i : ℕ) := F n (primes N) (ramp (Real.log N)) (point n i)^2

theorem mask_le (n N i : ℕ) : mask n N i ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => I_nn ..)

theorem mask_miss (hn : (2*H)^4 ≤ n) (hi : i < H)
    (hf : ¬∃ y, P n (point n i) y) : mask n N i*(J n N i+2) ≤ 0 := by
  by_cases h : i ∈ live n N H
  · rw [J_of_miss hn h hf]; norm_num
  rw [live_spec,not_and] at h
  specialize h hi
  push Not at h
  obtain ⟨p,hp,hb⟩ := h
  have ht : mask n N i ≤ 0 := by
    apply sub_nonpos.mpr
    apply le_trans _ (single_le_sum (s:=primes N) (f:=fun q => I n q (point n i))
      (fun q _ => I_nn ..) hp)
    rw [I,if_pos hb]
  have ha : -2 ≤ J n N i := proper_lower _
  exact mul_nonpos_of_nonpos_of_nonneg ht (by linarith)

theorem sqRamp_bound (hn : 0 < N) (n i : ℕ) :
    sqRamp n N i ≤ budget N (Real.log N) := by
  rw [sqRamp,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (F_abs ..) 2).trans
    (cost_ramp (Real.log_nonneg (by exact_mod_cast hn)))

theorem mask_sum (n N H : ℕ) :
    ∑ i ∈ range H, mask n N i*sqRamp n N i =
      (∑ i ∈ range H, sqRamp n N i) -
        ∑ p ∈ primes N, ∑ i ∈ range H, I n p (point n i)*sqRamp n N i := by
  simp only [mask,sub_mul,one_mul,sum_mul,sum_sub_distrib]
  rw [sum_comm (s:=range H) (t:=primes N)]

theorem mask_raw (n H : ℕ) (hn : 0 < N) :
    H * (second (primes N) (ramp (Real.log N)) - penaltySum N (Real.log N)) ≤
      (∑ i ∈ range H, mask n N i*sqRamp n N i) +
      (1+4*((primes N).card:ℝ))*budget N (Real.log N) := by
  let u := Real.log N
  have hu : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hn)
  have h := (abs_le.mp ((approx_F n (Subset.refl (primes N)) (ramp u)).2 (phase n) 2 H
    fun _ hq => prime_odd hq)).1
  have hi (p : ℕ) (hp : p ∈ primes N) :
      (∑ i ∈ range H, I n p (point n i)*sqRamp n N i) ≤
        (H:ℝ)*(g p*second ((primes N).erase p) (diffW p (ramp u)))+4*budget N u := by
    have he := (abs_le.mp ((approx_F_internal n hp (ramp u)).2 (phase n) 2 H
      fun _ hq => prime_odd hq)).2
    change (∑ i ∈ range H, I n p (phase n+2*i)*F n (primes N) (ramp u) (phase n+2*i)^2) ≤ _
    linarith only [he,cost_diff_ramp hu hp]
  change -(cost (primes N) (ramp u)^2) ≤
    (∑ i ∈ range H, sqRamp n N i) - _ at h
  have ht := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  change _ ≤ (H:ℝ)*penaltySum N u + _ at ht
  rw [mask_sum]
  unfold u at *
  linarith only [h,ht,cost_ramp (N:=N) hu]


theorem mask_lower (n : ℕ) (hn : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    0.011 * H * B N * (Real.log N)^2 ≤ ∑ i ∈ range H, mask n N i*sqRamp n N i := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hp : 0 < Real.log N := by linarith [D_ge]
  have hb := B_pos N
  have h₁ := mul_le_mul_of_nonneg_left (main_margin hn hz) (Nat.cast_nonneg (α:=ℝ) H)
  have h₂ := mul_le_mul_of_nonneg_left (A_base hn ht)
    (show 0 ≤ (H:ℝ)*Real.log N by positivity)
  linarith only [h₁,h₂,mask_raw n H hn,budget_bound hn ht hh,
    show 0 ≤ (H:ℝ)*B N*(Real.log N)^2 by positivity]

theorem single_budget (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    3*N*budget N (Real.log N) ≤ 0.001*H*B N*(Real.log N)^2 := by
  have hb := B_pos N
  have he : 3000 * N * Real.exp (2*Real.log N) * B N^20 ≤ H := by
    have hp : 0 < (N:ℝ) := by exact_mod_cast hn
    apply le_trans _ hh
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hp.ne',
      Real.log_exp, Real.log_pow, Nat.cast_ofNat]
    linarith only [log_huge hz,B_log hn hz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3000)]
  have hf := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.log N))
  have hi := mul_le_mul_of_nonneg_right (B_ge N)
    (show 0 ≤ (H:ℝ)*(Real.log N)^2 by positivity)
  unfold budget
  linarith only [hf,hi]

def signedTotal (n N H : ℕ) := ∑ i ∈ range H, mask n N i * J n N i * sqRamp n N i

theorem missed_signed (hN : 1 < N) (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ N^k)
    (hk : 2^k ≤ N) (hf : ¬GoalAt n) :
    signedTotal n N H + 2*(∑ i ∈ range H, mask n N i*sqRamp n N i) ≤
      3*N*budget N (Real.log N) := by
  obtain ⟨t,hs,hc,ht⟩ := misses_subset (range H) hf
  let v := fun i => mask n N i*(J n N i+2)*sqRamp n N i
  have he (i : ℕ) : v i ≤ 3*N*budget N (Real.log N) := by
    obtain ⟨ha,hb⟩ := J_bound hN hy hk i
    have h₁ := mul_le_mul_of_nonneg_right (mask_le n N i)
      (show 0 ≤ J n N i+2 by linarith)
    apply mul_le_mul _ (sqRamp_bound (by omega) n i) (sq_nonneg _) (by positivity)
    linarith only [h₁,hb,show (1:ℝ) ≤ N by exact_mod_cast hN.le]
  have h₁ : (∑ i ∈ range H \ t, v i) ≤ 3*N*budget N (Real.log N) := by
    apply le_trans (sum_le_sum fun i _ => he i)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_of_le_one_left (mul_nonneg (by positivity) (budget_nonneg ..))
    rw [card_sdiff_of_subset hs]
    exact_mod_cast (by omega : (range H).card-t.card ≤ 1)
  have h₂ : ∑ i ∈ t, v i ≤ 0 := sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
    (mask_miss hn (mem_range.mp (hs hi)) (ht i hi)) (sq_nonneg _)
  have h₃ : (∑ i ∈ range H, v i) =
      signedTotal n N H + 2*(∑ i ∈ range H, mask n N i*sqRamp n N i) := by
    rw [signedTotal,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold v; ring
  rw [← h₃,← sum_sdiff hs]
  exact (add_le_add h₁ h₂).trans (by simp)


theorem signed_upper (hN : 1 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^k) (hk : 2^k ≤ N) (hf : ¬GoalAt n) :
    signedTotal n N H ≤ -(0.021 * H * B N * (Real.log N)^2) := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have h₁ := mask_lower n (by omega : 0 < N) hz hh
  have h₂ := single_budget (by omega : 0 < N) ht hh
  linarith only [h₁,h₂,missed_signed hN hn hy hk hf]

end
end SplitSieve

end A262954
