import TailThird4
namespace FourSquareRefinement.Sieve
open Finset Real
variable {p q Y X : ℕ} [Fact p.Prime]

lemma aggregate (hp : p%4=3) (hY : 2≤Y) (hX : Y≤top p) (hA : 0<log Y-29)
    (h : ∀ q ∈ factors p, Y<q) :
    log Y-29≤ (log Y-29)*(49/20)*log (log (top p)/(log Y-29))+70 := by
  have ht : (p:ℝ) ≤ 2 * ∑ q ∈ factors p, (#(joint p q):ℝ) := by
    have hu : #(bad p) ≤ ∑ q ∈ factors p, #(joint p q) :=
      (card_le_card joint_cover).trans card_biUnion_le
    exact_mod_cast (manyBad hp).trans (Nat.mul_le_mul_left 2 hu)
  have h₁ := mul_le_mul_of_nonneg_left ht hA.le
  rw [mul_sum,mul_sum] at h₁
  have h₂ := h₁.trans (sum_le_sum (fun q hq => joint_one hA hq
    (by linarith [log_le_log (show 0<(Y:ℝ) by exact_mod_cast (show 0<Y by omega)) (show (Y:ℝ)≤q by exact_mod_cast (h q hq).le)])))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h₂
  have hh := reciprocals (s:=factors p) hY hX hA (fun q hq =>
    ⟨(factor_iff.mp hq).1.1,(factor_iff.mp hq).1.2.1,h q hq,(factor_iff.mp hq).2⟩)
  have hn : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0≤(p:ℝ)*(log Y-29)*(49/20) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (sum_tail hY hX h) (show 0≤(p:ℝ)*(11/20) by positivity)
  apply le_of_mul_le_mul_left _ hn
  linarith only [h₂,h₃,h₄,factor_sum p,hn]

lemma log_margin {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    A*log (B/A) ≤ (20/49-1)*A+2*B/3 := by
  have hr : log ((3:ℝ)/2) ≤ 20/49 := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith [log_three_lt_d9,log_two_gt_d9]
  have he : log (B/A)=log ((3:ℝ)/2)+log (2*B/(3*A)) := by
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1;field_simp
  rw [he]
  have h := log_le_sub_one_of_pos (by positivity : 0<2*B/(3*A))
  have hh := mul_le_mul_of_nonneg_left (add_le_add hr h) hA.le
  apply hh.trans
  apply le_of_eq
  field_simp
  ring


end FourSquareRefinement.Sieve
