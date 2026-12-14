import R6bq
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

def observe (c n Z X p i : ℕ) : ℚ :=
  ∑ d ∈ rdiv Z (quotient n p i) with d ≤ X, (chi c d:ℚ)

def masked (c n Z X p r s i : ℕ) : ℚ :=
  if i%p^2=r then 2^s * (observe c n Z X p i - modelQ c n Z X) else 0

theorem model_le (hg : Fine K Z) (hn : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K) (c : ℕ) :
    |modelQ c n Z X| ≤ (2:ℚ)^(8*(K+7)+1) := by
  have h : |(modelQ c n Z X:ℝ)| ≤ (cap K:ℝ) := by
    rw [castQ,pred]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (MainWeight.absolute_cap hg hn hx)
    exact (sum_congr rfl fun d hd => abs_cf c n (rough_odd hg.1 (mem_rough.mp hd).2.2)).le
  rw [← Rat.cast_abs,MainWeight.cap] at h
  exact_mod_cast h

theorem obs_bound (hz : 1 < Z) (hn : 8*n+1 ≤ Z^K) (c X p i : ℕ) :
    |observe c n Z X p i| ≤ 2^K := by
  by_cases h : quotient n p i = 0
  · simp [observe,rdiv,h]
  have hd := rdiv_card hz (Nat.pos_of_ne_zero h)
    ((q_le n p i).trans ((Nat.div_le_self ..).trans hn))
  apply le_trans (abs_sum_le_sum_abs ..)
  have he (m : ℕ) : |(chi c m:ℚ)| = 1 := by unfold DivSum.chi; split <;> norm_num
  simp only [he,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le _ _).trans hd

theorem masked_bound (hg : Fine K Z) (hn : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K) (c p r s i : ℕ) :
    |masked c n Z X p r s i| ≤ 2^(s+(8*(K+7)+2)) := by
  unfold masked
  split
  · rw [abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^s),pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (by omega : K ≤ 8*(K+7)+1)
    exact (abs_sub ..).trans (by linarith only [h,model_le hg hn hx c,obs_bound hg.1 hn c X p i])
  rw [abs_zero]
  positivity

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

theorem mask_sum (hn : (2*H)^4 ≤ n) (g : works n H p r) (Z c X s : ℕ) :
    ((∑ i ∈ survivorsP n H Z p r, masked c n Z X p r s i:ℚ):ℝ) =
      2^s * (measured c n Z H p r X - (survivorsP n H Z p r).card*pred c n Z X) := by
  have he (i) (hi : i ∈ survivorsP n H Z p r) :
      (masked c n Z X p r s i:ℝ) =
        2^s*(Joint.near c X (quotient n p i)-pred c n Z X) := by
    rw [masked,if_pos (mem_filter.mp (member hi).2).2,Rat.cast_mul,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_sub,castQ,observe,qdiv hn g hi,Rat.cast_sum,Joint.near]
    simp only [Rat.cast_intCast]
  rw [Rat.cast_sum,sum_congr rfl he,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rfl

set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem small_sum (h : Room n H p j K s) (f : branch c n (cutoff j) p)
    (g : works n H p r) (hx : X ≤ cutoff j^K)
    (hg : Flat H (cutoff j) (p^2) (4*s) (masked c n (cutoff j) X p r s) (Bands.small j)) :
    |((∑ i ∈ survivorsP n H (cutoff j) p r, masked c n (cutoff j) X p r s i:ℚ):ℝ)| ≤
      ((survivorsP n H (cutoff j) p r).card:ℝ)/8 := by
  have h₁ := Refine.flat_line (by unfold Bands.small; positivity)
    (by positivity : (0:ℚ) ≤ 2^(s+(8*(K+7)+2))) (fun i _ => masked_bound h.ready h.roof
      hx c p r s i) hg h.length h.moment n f.free g.1
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (Flex.amount_flat n h.budget) (by positivity))
  rw [← mul_assoc] at h₂
  have hv := h₂.trans (mul_le_mul_of_nonneg_right (h.lower f g) (by positivity))
  have he := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs] at he
  apply he.trans
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (survivorsP n H (cutoff j) p r).card]

end
end Divide

end A262954
