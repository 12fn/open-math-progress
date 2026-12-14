import R6bw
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

def Big (c n H Z p m k D X : ℕ) :=
  Flex.errorSize n H m / 2 < |∑ d ∈ interval Z p D X, term c n H m k d|

theorem late_sum (hj : Flex.atLeast K s ≤ j) (hg : Fine K (cutoff j))
    (ht : 8*n+1 ≤ cutoff j^K) (hz : cutoff j ≤ 8*n+1) (hx : X ≤ cutoff j^K)
    (hm : Refine.extendsBy (cutoff j) (p^2) m) (hk : k < m)
    (hw : 16 ≤ start H m K s j)
    (hv : H/(m:ℚ)/2^(240*j+124+s) < |sumD c n H m k p (cutoff j) X| + 8*(cap K:ℚ)) :
    start H m K s j < X ∧ Big c n H (cutoff j) p m k (start H m K s j) X := by
  let W := start H m K s j
  let δ := H/(m:ℚ)/2^(240*j+124+s+1)
  have hp : 0 < m := by omega
  have hd := start_bound hp s j H K
  have hb : 16*(cap K:ℚ) ≤ (W:ℚ)*cap K := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hw) (Nat.cast_nonneg _)
  have h₁ : 2*δ < |sumD c n H m k p (cutoff j) X| + 8*(cap K:ℚ) := by
    apply lt_of_eq_of_lt _ hv
    unfold δ
    rw [pow_succ];field_simp
  have h₂ : 32*(cap K:ℚ) ≤ δ := by unfold W at hb;unfold δ;linarith only [hb,hd]
  have hs (Y) (ha : Y ≤ X) (hb : Y ≤ W) : |sumD c n H m k p (cutoff j) Y| ≤ δ :=
    (small_sumD hg ht (ha.trans hx) hm hk H c).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)) (by norm_num)).trans hd)
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have hw' : W < X := lt_of_not_ge fun he => by linarith only [hs X le_rfl he,h₁,h₂,hδ]
  refine ⟨hw',?_⟩
  rw [split hw'.le] at h₁
  have he : Flex.errorSize n H m ≤ δ := div_le_div_of_nonneg_left
    (by positivity) (by positivity) (by exact_mod_cast Flex.log_le hj hz)
  unfold Big
  change Flex.errorSize n H m / 2 < |∑ d ∈ interval (cutoff j) p W X, term c n H m k d|
  linarith only [he,h₁,h₂,hs W hw'.le le_rfl,abs_add_le (sumD c n H m k p (cutoff j) W)
    (∑ d ∈ interval (cutoff j) p W X, term c n H m k d),hδ]

end
end Divide

end A262954
