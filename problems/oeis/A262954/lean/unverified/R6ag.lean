import R6af
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)

theorem fan_eval (K s : ℕ) :
    (fan K s:ℝ)*(tol s/8) = 2^K := by
  rw [fan,tol,pow_add,pow_add]
  push_cast
  field_simp

theorem gap_numeric {P : ℝ} (h : 32 ≤ P*tol s) (K : ℕ) :
    P*2^K + (fan K s:ℝ)*8 < (fan K s:ℝ)*(P*(tol s/2)) := by
  have hp : (0:ℝ) < fan K s := by exact_mod_cast fan_pos _ _
  rw [← fan_eval K s]
  linarith only [hp,mul_le_mul_of_nonneg_left h hp.le]

theorem panel_low (hc : c=1 ∨ c=2) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (hp : Panel c n Z R h) (hh : tol s ≤ h)
    (ha : fan K s ≤ Z) (hs : 32 ≤ (pool n H Z).card*tol s) (hf : ¬ GoalAt n) :
    ∃ X, inside (8*n+1) X ∧
      totalAt c n Z H X < (pool n H Z).card*(pred c n Z X - tol s/4) := by
  by_contra! h₀
  let A := fan K s
  have h₁ := paired_upper hc hn hu hz hp.pos (fan_pos K s) ha hf
  have h₂ (k) (hk : k ∈ range A) :
      (pool n H Z).card*(tol s/2) ≤ totalAt c n Z H (leftEnd R A k) +
        totalAt c n Z H (rightEnd (8*n+1) R A k) := by
    obtain ⟨h₃,h₄,h₅⟩ := hp.spec A k (mem_range.mp hk)
    apply le_trans _ (add_le_add (h₀ _ h₃) (h₀ _ h₄))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,h₅]) (by positivity)
  have hh' := (sum_le_sum h₂).trans h₁
  rw [sum_const,card_range,nsmul_eq_mul] at hh'
  exact (gap_numeric hs K).not_ge hh'

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)

def obs (c n Z X i : ℕ) : ℚ :=
  ∑ m ∈ rdiv Z (Sift.residual n i) with m ≤ X, (chi c m:ℚ)
def modelQ (c n Z X : ℕ) := ∑ d ∈ roughSet Z X, (Short.single c n d:ℚ)
def contrast (c n Z X i : ℕ) := obs c n Z X i - modelQ c n Z X
def weightFun (c n Z X s i : ℕ) := (2:ℚ)^s * contrast c n Z X i

theorem castQ (c n Z X : ℕ) : (modelQ c n Z X:ℝ) = pred c n Z X := by
  rw [modelQ,Rat.cast_sum];rfl

theorem obs_le (hz : 1 < Z) (hk : 8*n+1 ≤ Z^K) (c X i : ℕ) :
    |obs c n Z X i| ≤ 2^K := by
  have hd := rdiv_card hz (res_pos n i) ((RedLog.residual_le n i).trans hk)
  apply le_trans (abs_sum_le_sum_abs ..)
  have he (m : ℕ) : |(chi c m:ℚ)| = 1 := by unfold chi; split <;> norm_num
  simp only [he,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le _ _).trans hd

theorem contrast_cast (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z) (c X : ℕ) :
    (contrast c n Z X i:ℝ) = near c X (residual n i) - pred c n Z X := by
  simp only [contrast,Rat.cast_sub,castQ,obs,Bands.pool_div hn hi,near,Rat.cast_sum,Rat.cast_intCast]

theorem contrast_sum (hn : (2*H)^4 ≤ n) (Z c X s : ℕ) :
    ((∑ i ∈ pool n H Z, weightFun c n Z X s i:ℚ):ℝ) =
      2^s * (totalAt c n Z H X - (pool n H Z).card*pred c n Z X) := by
  unfold weightFun
  rw [← mul_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_sum,
    sum_congr rfl (fun i hi => contrast_cast hn hi c X),sum_sub_distrib,sum_const,nsmul_eq_mul]
  rfl

end
end Joint

end A262954
