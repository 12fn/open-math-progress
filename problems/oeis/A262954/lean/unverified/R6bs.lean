import R6br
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
theorem panel_low' (f : branch c n Z p) (hw : works n H p r) (hc : c=1 ∨ c=2) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (hp : Test c n Z R (top n p) h) (hh : tol s ≤ h)
    (ha : fan K s ≤ Z) (hs : 32 ≤ (survivorsP n H Z p r).card*tol s) (hf : ¬ GoalAt n) :
    ∃ X ≤ 4*root n, 
      measured c n Z H p r X < (survivorsP n H Z p r).card*(pred c n Z X - tol s/4) := by
  by_contra! h₀
  let A := fan K s
  have h₁ := upper hc hn hu hz hp.pos (fan_pos K s) ha f hw hf
  have h₂ (k) (hk : k ∈ range A) :
      (survivorsP n H Z p r).card*(tol s/2) ≤ measured c n Z H p r (leftEnd R A k) +
        measured c n Z H p r (rightEnd (top n p) R A k) := by
    obtain ⟨_,h₃,_,h₄,h₅⟩ := hp.spec A k (mem_range.mp hk)
    apply le_trans _ (add_le_add (h₀ _ h₃) (h₀ _ h₄))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,h₅]) (by positivity)
  have hh' := (sum_le_sum h₂).trans h₁
  rw [sum_const,card_range,nsmul_eq_mul] at hh'
  exact (gap_numeric hs K).not_ge hh'

theorem force (f : branch c n (cutoff j) p) (hw : works n H p r) (hn : 2 ≤ n)
    (g : Room n H p j K s) (hc : c=1 ∨ c=2)
    (hp : Test c n (cutoff j) R (top n p) h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    ∃ X ≤ 4*root n,  ∃ m ≤ p^2*cutoff j^(4*s), Refine.extendsBy (cutoff j) (p^2) m ∧
      ∃ k < m, H/(m:ℚ)*Bands.small j <
        |∑ i ∈ line H m k, masked c n (cutoff j) X p r s i| := by
  obtain ⟨X,hx,hl⟩ := panel_low' f hw hc g.space g.roof (cutoff_le j) hp hh g.wide (enough g f hw) hf
  refine ⟨X,hx,?_⟩
  by_contra! hg
  have hv := small_sum g f hw (hx.trans ((MainWeight.root_bound hn).trans g.roof)) hg
  rw [mask_sum (MainWeight.size_of_gap (cutoff_le j) g.space) hw] at hv
  have ht : 0 < ((survivorsP n H (cutoff j) p r).card:ℝ) := by
    have := (enough g f hw)
    have h : 0 < (survivorsP n H (cutoff j) p r).card*tol s := by linarith
    exact pos_of_mul_pos_left h (tol_pos s).le
  have he := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^s)
  have hu : (2:ℝ)^s*((survivorsP n H (cutoff j) p r).card*(tol s/4)) =
      ((survivorsP n H (cutoff j) p r).card:ℝ)/4 := by unfold tol; field_simp
  linarith only [he,hu,(abs_le.mp hv).1,ht]


end
end Divide

end A262954
