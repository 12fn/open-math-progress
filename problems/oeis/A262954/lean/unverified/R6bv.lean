import R6bu
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

theorem obs_error (f : branch c n Z p) (hz : 1 < Z) (ht : 8*n+1 ≤ Z^K)
    (hn : (2*H)^4 ≤ n) (g : works n H p r) (hs : line H m k ⊆ line H (p^2) r)
    (X : ℕ) : |∑ i ∈ line H m k, (observe c n Z X p i-seen c n Z X p i)| ≤ 4*(cap K:ℚ) := by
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
  exact mul_le_mul (by exact_mod_cast f.few hn m k)
    (by rw [MainWeight.cap,Nat.cast_pow,Nat.cast_ofNat];exact pow_le_pow_right₀ (by norm_num) (by omega))
    (by positivity) (by norm_num)

end
end Divide
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

def sumD (c n H m k p Z X : ℕ) := ∑ d ∈ off Z p X, term c n H m k d

theorem as_terms (hz : 1 < Z) (c n H m k p X : ℕ) :
    ∑ i ∈ line H m k, (seen c n Z X p i-mainOff c n Z X p) =
      sumD c n H m k p Z X := by
  unfold seen mainOff sumD
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sum,sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,term,Bands.freq,Short.single,
    if_pos (rough_odd hz (mem_rough.mp (mem_filter.mp hd).1).2.2)]
  ring

theorem approximate (f : branch c n Z p) (hg : Fine K Z) (ht : 8*n+1 ≤ Z^K)
    (hx : X ≤ Z^K) (hn : (2*H)^4 ≤ n) (hm : p^2 ∣ m) (hk : k < m)
    (g : works n H p r) (hs : line H m k ⊆ line H (p^2) r) :
    |∑ i ∈ line H m k, (observe c n Z X p i-modelQ c n Z X)| ≤
      |sumD c n H m k p Z X| + 8*(cap K:ℚ) := by
  have h₁ := obs_error f hg.1 ht hn g hs X
  have h₂ := model_error f hg ht hx hn hm hk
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
end Divide

end A262954
