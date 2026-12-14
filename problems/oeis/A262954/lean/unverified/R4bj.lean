import R4bi
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}

theorem fee_tiny (n J : ℕ) : fee n J ≤ 1/192 := by
  have he : (1:ℝ) ≤ bits n := by exact_mod_cast bits_pos n
  have hh := mul_le_mul_of_nonneg_left he (fee_nn n J)
  linarith only [fee_small n J,hh]

theorem height_gap (hd : d ∈ first (ground n) J) :
    height d = Real.log (modulus d) := mod_height (ground_ps (first_mem.mp hd).1)

theorem top_term (hd : d ∈ first (ground n) J) (ht : price n J d ≤ 1/64) :
    8*n+1 < 2*modulus d := by
  have he := (abs_le.mp (price_error hd)).1
  have h₁ := le_max_left (scale n-height d) (0:ℝ)
  change scale n-height d ≤ ramp (scale n) d at h₁
  by_contra! hu
  have hv : (0:ℝ)< modulus d := by exact_mod_cast mod_val (ground_ps (first_mem.mp hd).1)
  have h₂ := Real.log_le_log (by positivity : (0:ℝ)<2*modulus d)
    (by exact_mod_cast hu : (2:ℝ)*modulus d ≤ ↑(8*n+1:ℕ))
  rw [Real.log_mul (by norm_num) hv.ne',← height_gap hd] at h₂
  change Real.log 2 + height d ≤ scale n at h₂
  linarith only [he,h₁,h₂,ht,Real.log_two_gt_d9,fee_tiny n J]

theorem below_top (hd : d ∈ first (ground n) J) (ht : 1/64 < price n J d) :
    height d + 1/96 ≤ scale n := by
  have he := (abs_le.mp (price_error hd)).2
  rw [ramp] at he
  rcases le_total 0 (scale n-height d) with h|h
  · rw [max_eq_left h] at he
    linarith only [he,ht,fee_tiny n J]
  rw [max_eq_right h] at he
  linarith only [he,ht,fee_tiny n J]

theorem below_limit (hd : d ∈ first (ground n) J) (ht : 1/64 < price n J d) :
    97*modulus d ≤ 96*(8*n+1) := by
  have he := below_top hd ht
  have hv : (0:ℝ)< modulus d := by exact_mod_cast mod_val (ground_ps (first_mem.mp hd).1)
  rw [height_gap hd,RedLog.scale,add_comm,← le_sub_iff_add_le,
    ← Real.log_div (by positivity) hv.ne'] at he
  have hu := he.trans (Real.log_le_sub_one_of_pos (by positivity))
  have hh := (le_div_iff₀ hv).mp (show 1/96 + 1 ≤ (↑(8*n+1:ℕ):ℝ) / modulus d by linarith)
  exact_mod_cast (show (97:ℝ)*modulus d ≤ 96*↑(8*n+1:ℕ) by linarith)


theorem seen_value (hs : d ⊆ ground n) (i : ℕ) :
    w (seen n i) d = if modulus d ∣ Sift.residual n i then 1 else 0 := by
  simp only [PairCut.prod_dvd_iff hs]
  split
  next h => exact prod_eq_one (fun p hp => if_pos (h p hp))
  next h =>
    push Not at h
    obtain ⟨p,hp,he⟩ := h
    exact prod_eq_zero hp (if_neg he)

theorem top_actual (hd : d ∈ first (ground n) J) (ht : price n J d ≤ 1/64) (i : ℕ) :
    0 ≤ signed (seen n i) d * price n J d := by
  have hs := (first_mem.mp hd).1
  rw [signed,seen_value hs]
  split
  next h =>
    have he := Nat.eq_of_dvd_of_lt_two_mul (res_pos n i).ne' h
      ((RedLog.residual_le n i).trans_lt (top_term hd ht))
    have hχ := PairCut.mu_chi (by decide : 1 < 3) hs
    have hv : DivSum.valid 1 (modulus d) :=
      .inl (by rw [← he]; unfold Sift.residual; omega)
    simp only [w,mu,prod_const,DivSum.chi,if_pos hv,Int.cast_one] at hχ
    rw [hχ,one_mul,one_mul]
    exact (cap_bounds ..).1
  simp

def top (n J : ℕ) := (first (ground n) J).filter fun d =>
  price n J d ≤ 1/64 ∧ modulus d ≤ 8*n+1

theorem level_half (hn : 0 < n) :
    ∑ d ∈ level n (8*n+1), w (roots n 3) d ≤ (↑(8*n+1:ℕ):ℝ)/2 :=
  Uniform.mass_half (roots_ok n 3 _) (by omega)


theorem top_mass (hn : 0 < n) (J : ℕ) : ∑ d ∈ top n J, w (rate n) d ≤ 1 := by
  have hs : top n J ⊆ level n (8*n+1) := by
    intro d hd
    obtain ⟨h,_,he⟩ := mem_filter.mp hd
    exact level_mem.mpr ⟨(first_mem.mp h).1,he⟩
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(↑(8*n+1:ℕ):ℝ)/2)
  rw [one_mul,sum_mul]
  apply le_trans _ (level_half hn)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs fun d hd _ =>
    Uniform.num_nn (roots_ok n 3 _) (level_mem.mp hd).1)
  refine sum_le_sum fun d hd => ?_
  obtain ⟨h,hp,_⟩ := mem_filter.mp hd
  rw [← rate_num (first_mem.mp h).1]
  apply mul_le_mul_of_nonneg_left _ (rate_nn ..)
  rw [div_le_iff₀ (by norm_num),mul_comm _ (2:ℝ)]
  exact_mod_cast (top_term h hp).le

theorem signed_past (hd : d ∈ first (ground n) J) (ht : 8*n+1 < modulus d) :
    signed (rate n) d * price n J d ≤ 0 := by
  have he := price_signed hd
  rw [show ramp (scale n) d = 0 from Explicit.vanish_gap (first_mem.mp hd).1 ht,mul_zero] at he
  rw [signed,mul_right_comm]
  exact mul_nonpos_of_nonpos_of_nonneg he (rate_nn ..)

def middle (n J : ℕ) := (first (ground n) J).filter fun d => 1/64 < price n J d

def core (n J : ℕ) (a : Input) := ∑ d ∈ middle n J, signed a d * price n J d

theorem core_seen (n J i : ℕ) : core n J (seen n i) ≤ rounded n J (seen n i) := by
  apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
  intro d hd he
  exact top_actual hd (le_of_not_gt (fun hh => he (mem_filter.mpr ⟨hd,hh⟩))) i

theorem core_mean (hn : 0 < n) (hj : 216*bits n^3 ≤ 2^J) :
    7/64 ≤ core n J (rate n) := by
  have he : rounded n J (rate n) - core n J (rate n) ≤ 1/64 := by
    rw [rounded,core,← sum_sdiff_eq_sub (show middle n J ⊆ first (ground n) J
      from filter_subset ..)]
    have hs : top n J ⊆ first (ground n) J \ middle n J := by
      intro d hd
      obtain ⟨hd,hp,_⟩ := mem_filter.mp hd
      exact mem_sdiff.mpr ⟨hd,fun h => hp.not_gt (mem_filter.mp h).2⟩
    apply le_trans _ (show (∑ d ∈ top n J, w (rate n) d) * (1/64) ≤ 1/64 by
      simpa using mul_le_mul_of_nonneg_right (top_mass hn J) (by norm_num : (0:ℝ)≤1/64))
    rw [sum_mul]
    apply le_trans _ (sum_le_sum fun d hd => show signed (rate n) d * price n J d ≤
        w (rate n) d * (1/64) from (le_abs_self _).trans (by
          rw [abs_mul,abs_signed,abs_of_nonneg (show 0 ≤ price n J d from (cap_bounds ..).1)]
          exact mul_le_mul_of_nonneg_left (mem_filter.mp hd).2.1 (rate_nn ..)))
    rw [← sub_nonpos,← sum_sdiff_eq_sub hs]
    refine sum_nonpos fun d hd => ?_
    obtain ⟨hd,hu⟩ := mem_sdiff.mp hd
    obtain ⟨hd,he⟩ := mem_sdiff.mp hd
    have hv := le_of_not_gt (show ¬1/64 < price n J d from fun h => he (mem_filter.mpr ⟨hd,h⟩))
    exact signed_past hd (lt_of_not_ge (fun h => hu (mem_filter.mpr ⟨hd,hv,h⟩)))
  linarith only [he,rounded_floor hn hj]

end
end Moments


end A262954
