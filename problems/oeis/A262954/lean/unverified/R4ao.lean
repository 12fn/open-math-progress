import R4an
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}
open RedLog (pool mem_pool pool_sub)
open Straight (ps w)
open ArithmeticFunction

theorem size_rate (hr : Suitable Z M r) (hp : p ∈ pool Z M) : 0 ≤ r p ∧ r p ≤ 2 := by
  obtain ⟨ha,_,hb,_⟩ := mem_pool.mp hp
  rcases hr p (Straight.mem_ps.mpr ⟨ha.pos,hb,ha⟩) with h|⟨_,_,h|h⟩ <;> rw [h] <;> norm_num

theorem pool_sdiff (Z M : ℕ) : pool Z M = primes M \ primes Z := by
  ext p
  simp only [mem_pool,mem_sdiff,mem_primes,lt_iff_not_ge]
  tauto

theorem abs_factor (hr : Suitable Z M r) (hd : d ⊆ pool Z M) :
    |w (factor r) d| = w r d / modulus d := by
  rw [factor_w,abs_div,abs_prod,abs_of_nonneg (Nat.cast_nonneg _)]
  congr 1
  exact prod_congr rfl fun p h => by rw [abs_neg,abs_of_nonneg (size_rate hr (hd h)).1]

theorem num_nn (hr : Suitable Z M r) (hd : d ⊆ pool Z M) : 0 ≤ w r d :=
  prod_nonneg fun _ h => (size_rate hr (hd h)).1

theorem odds_bound (hr : Suitable Z M r) (hd : d ⊆ pool Z M) :
    w r d / modulus d ≤ mass d := by
  rw [modulus,Nat.cast_prod,w,← prod_div_distrib]
  refine prod_le_prod (fun p hp => div_nonneg (size_rate hr (hd hp)).1 (by positivity))
    fun p hp => ?_
  have he := log_odds_range (mem_filter.mp (hd hp)).1
  exact (div_le_div_of_nonneg_right (size_rate hr (hd hp)).2 (Nat.cast_nonneg _)).trans
    (he.1.trans he.2)

theorem ratio_sum (hz : Z ≤ M) :
    (∑ d ∈ (pool Z M).powerset, mass d) * SplitSieve.B Z = SplitSieve.B M := by
  rw [B_prod,B_prod,← prod_sdiff (f:=fun p => 1+odds p) (primes_mono hz),
      ← pool_sdiff,prod_one_add,prod_one_add]
  rfl


def recipSum (r : ℕ → ℝ) (Z M : ℕ) :=
  ∑ d ∈ (pool Z M).powerset, w r d / modulus d

theorem recip_bound (hz : 0 < Z) (hl : 0 < Real.log Z) (hc : 4*C ≤ Real.log Z)
    (hm : Z ≤ M) (hr : Suitable Z M r) :
    recipSum r Z M ≤ 3*Real.log M/Real.log Z := by
  have hb := B_pos Z
  have hv := B_pos M
  have h₁ := Real.log_le_log (by exact_mod_cast hz : (0:ℝ) < Z) (by exact_mod_cast hm : _ ≤ (M:ℝ))
  have h₂ := hl.trans_le h₁
  apply le_trans (sum_le_sum (fun d hd => odds_bound hr (mem_powerset.mp hd)))
  have he : (∑ d ∈ (pool Z M).powerset, mass d) = SplitSieve.B M / SplitSieve.B Z :=
    (eq_div_iff hb.ne').mpr (ratio_sum hm)
  rw [he,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_div hv.ne' hb.ne',Real.log_div (by positivity) hl.ne',
    Real.log_mul (by norm_num) h₂.ne']
  have hh : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  linarith only [hh,B_ratio_log hz hl hm,(div_le_one hl).mpr hc]

end
end Uniform


end A262954
