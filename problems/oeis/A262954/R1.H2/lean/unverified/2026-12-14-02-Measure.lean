import Estimate
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem absent (f : Factor n Z p) (g : works n H p r) (hi : i ∈ line H (p^2) r)
    (hv : ¬ p^3 ∣ residual n i) (X c : ℕ) : skip c n Z X p i = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,hc⟩ := mem_filter.mp hd
  have ht := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hp : p ∣ d := not_not.mp (mt f.prime.coprime_iff_not_dvd.mpr hc)
  exact (hv (by rw [← g.eq hi,pow_succ];exact Nat.mul_dvd_mul_left _ (hp.trans ht))).elim

theorem obs_error (f : branch c n Z p) (hz : 1 < Z) (ht : 8*n+1 ≤ Z^K)
    (hsz : (4*(Z*H))^4 ≤ n) (g : works n H p r) (hs : line H m k ⊆ line H (p^2) r)
    (X : ℕ) : |∑ i ∈ line H m k, (observe c n Z X p i-seen c n Z X p i)| ≤ 4*(p:ℚ)^2*(cap K:ℚ) := by
  have hn := MainWeight.size_of_gap hz hsz
  have he (i) (hi : i ∈ line H m k) :
      observe c n Z X p i-seen c n Z X p i = skip c n Z X p i := by
    rw [seen_eq hn g (hs hi),sub_eq_iff_eq_add,add_comm]
    exact (sum_filter_add_sum_filter_not ((rdiv Z (quotient n p i)).filter (· ≤ X))
      (fun d => p.Coprime d) (fun d => (chi c d:ℚ))).symm
  rw [sum_congr rfl he]
  rcases f with rfl|⟨rfl,f⟩
  · have hv (i) : skip c n Z X 1 i = 0 := sum_eq_zero
      (fun d hd => ((mem_filter.mp hd).2 (Nat.coprime_one_left d)).elim)
    simp only [hv,sum_const_zero,abs_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  rw [← sum_filter_of_ne fun i hi hh => Classical.byContradiction fun h => hh (absent f g (hs hi) h X 1)]
  apply (abs_sum_le_sum_abs ..).trans
  have h₁ (i) (hi : i ∈ (line H m k).filter fun i => p^3 ∣ residual n i) :
      |skip 1 n Z X p i| ≤ 2^K := by
    have h := out_odd (c:=1) (Or.inr ⟨rfl,f⟩) g (hs (mem_filter.mp hi).1)
    exact skip_le hz ht (by omega) X 1
  apply (sum_le_sum h₁).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul (by exact_mod_cast f.few hz hsz m k)
    (by rw [MainWeight.cap,Nat.cast_pow,Nat.cast_ofNat];exact pow_le_pow_right₀ (by norm_num) (by omega))
    (by positivity) (by positivity)

theorem approximate (f : branch c n Z p) (hg : Fine K Z) (ht : 8*n+1 ≤ Z^K)
    (hx : X ≤ Z^K) (hsz : (4*(Z*H))^4 ≤ n) (hm : p^2 ∣ m) (hk : k < m)
    (g : works n H p r) (hs : line H m k ⊆ line H (p^2) r) :
    |∑ i ∈ line H m k, (observe c n Z X p i-modelQ c n Z X)| ≤
      |sumD c n H m k p Z X| + 8*(p:ℚ)^2*(cap K:ℚ) := by
  have h₁ := obs_error f hg.1 ht hsz g hs X
  have h₂ := model_error f hg ht hx hsz hm hk
  rw [← as_terms hg.1]
  have h₃ := abs_nonneg (α:=ℚ) (modelQ c n Z X-mainOff c n Z X p)
  rw [sum_sub_distrib] at h₁
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) (line H m k).card),← abs_mul,mul_sub] at h₂
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,
    le_abs_self ((∑ i ∈ line H m k, seen c n Z X p i)-(line H m k).card*mainOff c n Z X p),
    neg_le_abs ((∑ i ∈ line H m k, seen c n Z X p i)-(line H m k).card*mainOff c n Z X p)]

end
end A262954.LongLine
