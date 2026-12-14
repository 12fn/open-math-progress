import Measure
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
theorem late_sum (hj : Flex.atLeast K s ≤ j) (hg : Fine K (cutoff j))
    (ht : 8*n+1 ≤ cutoff j^K) (hz : cutoff j ≤ 8*n+1) (hx : X ≤ cutoff j^K)
    (hm : Refine.extendsBy (cutoff j) (p^2) m) (hk : k < m)
    (hw : 16*p^2 ≤ start H m K s j)
    (hv : H/(m:ℚ)/2^(240*j+124+s) < |sumD c n H m k p (cutoff j) X| + 8*(p:ℚ)^2*(cap K:ℚ)) :
    start H m K s j < X ∧ Big c n H (cutoff j) p m k (start H m K s j) X := by
  let W := start H m K s j
  let δ := H/(m:ℚ)/2^(240*j+124+s+1)
  have hp : 0 < m := by omega
  have hd := start_bound hp s j H K
  have hb : 16*(p:ℚ)^2*(cap K:ℚ) ≤ (W:ℚ)*cap K := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hw) (Nat.cast_nonneg _)
  have h₁ : 2*δ < |sumD c n H m k p (cutoff j) X| + 8*(p:ℚ)^2*(cap K:ℚ) := by
    apply lt_of_eq_of_lt _ hv
    unfold δ
    rw [pow_succ];field_simp
  have h₂ : 32*(p:ℚ)^2*(cap K:ℚ) ≤ δ := by unfold W at hb;unfold δ;linarith only [hb,hd]
  have hs (Y) (ha : Y ≤ X) (hb : Y ≤ W) : |sumD c n H m k p (cutoff j) Y| ≤ δ :=
    (small_sumD hg ht (ha.trans hx) hm hk H c).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)) (by norm_num)).trans hd)
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have hw' : W < X := lt_of_not_ge fun he => by linarith only [hs X le_rfl he,h₁,h₂,hδ]
  refine ⟨hw',?_⟩
  rw [Divide.split hw'.le] at h₁
  have he : Flex.errorSize n H m ≤ δ := div_le_div_of_nonneg_left
    (by positivity) (by positivity) (by exact_mod_cast Flex.log_le hj hz)
  unfold Big
  change Flex.errorSize n H m / 2 < |∑ d ∈ interval (cutoff j) p W X, term c n H m k d|
  linarith only [he,h₁,h₂,hs W hw'.le le_rfl,abs_add_le (sumD c n H m k p (cutoff j) W)
    (∑ d ∈ interval (cutoff j) p W X, term c n H m k d),hδ]


theorem branch.le (f : branch c n Z p) : (p^2)^1000 ≤ (8*n+1)^101 := by
  rcases f with rfl|⟨_,f⟩
  · rw [one_pow,one_pow]; exact Nat.one_le_pow _ _ (by omega)
  have hp := f.prime.pos
  rw [← pow_mul]
  have h : (p:ℝ)^2000 ≤ (↑(8*n+1:ℕ):ℝ)^101 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    rw [Nat.cast_ofNat,Nat.cast_ofNat]
    have ht := f.hi
    unfold unit at ht
    linarith only [ht,Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)]
  exact_mod_cast h

theorem total_step (f : branch c n Z p) (hs : 10000 ≤ s)
    (hz : 1 < Z) (hn : Z^(120*s) ≤ 8*n+1) :
    (p^2 * Z^(4*s+498))^1000 ≤ (8*n+1)^135 := by
  rw [mul_pow,← pow_mul Z,show 135=101+34 by rfl,pow_add (8*n+1) 101 34]
  refine Nat.mul_le_mul f.le (le_trans ?_ (Nat.pow_le_pow_left hn 34))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem room_length (f : branch c n Z p) (hs : 10000 ≤ s)
    (hz : 1 < Z) (hn : Z^(120*s) ≤ 8*n+1) (hh : (8*n+1)^249 ≤ H^1000) :
    p^2*Z^(4*s+498) ≤ H := by
  apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
  exact (total_step f hs hz hn).trans ((Nat.pow_le_pow_right (by omega) (by decide)).trans hh)

set_option maxHeartbeats 500000 in
theorem bound_start (g : Room n H p j K s) (f : branch c n (cutoff j) p)
    (hj : Flex.atLeast K s ≤ j) (hs : 10000 ≤ s) (hn : cutoff j^(120*s) ≤ 8*n+1)
    (hh : (8*n+1)^249 ≤ H^1000) (hp : 0 < m) (hm : m ≤ p^2*cutoff j^(4*s)) :
    16 ≤ start H m K s j ∧ (8*n+1)^114 ≤ (start H m K s j)^1000 := by
  have hb : 0 < Joint.budget K s j := by unfold Joint.budget MainWeight.cap; positivity
  have ht := adjusted hj hm
  have hw : 16 ≤ start H m K s j :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hp hb)).mpr (ht.trans g.length)
  refine ⟨hw,?_⟩
  let W := start H m K s j
  have hu : H ≤ W * (p^2*cutoff j^(4*s+498)) := by
    apply le_trans (Nat.lt_mul_div_succ H (Nat.mul_pos hp hb)).le
    change _*(W+1) ≤ _
    apply le_trans _ (Nat.mul_le_mul_left _ ht)
    rw [mul_comm W,mul_comm 16,mul_assoc (m*_)]
    exact Nat.mul_le_mul_left _ (by unfold W;omega)
  have he := hh.trans (Nat.pow_le_pow_left hu 1000)
  rw [mul_pow] at he
  have h₁ := he.trans (Nat.mul_le_mul_left _ (total_step f hs (cutoff_le j) hn))
  rw [show 249 = 114+135 by rfl,pow_add] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ (pow_pos (Nat.succ_pos (8*n)) 135)


end
end A262954.LongLine
