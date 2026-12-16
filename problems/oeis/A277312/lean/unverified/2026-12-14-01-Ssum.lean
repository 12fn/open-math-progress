import Sbox
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma boxes_count {R Y a w : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y)
    (ha : 0 < a) (ha' : a ≤ Y) (hw : 0 < w) :
    ((boxes R Y a w).card:ℝ)*meetThreshold R Y ≤
      Real.exp (6 * Real.log Y/R)^4 * (5 * Y) * ((a:ℝ)⁻¹ * (w:ℝ)⁻¹) := by
  let E := Real.exp (6 * Real.log Y/R)
  have hf : 0 < meetThreshold R Y := Real.exp_pos _
  have he : 0 < E := Real.exp_pos _
  change _ ≤ E^4 * _ * _
  rw [show E^4 = E*(E*(E*E)) by ring]
  simp only [mul_assoc]
  refine union_with_cost hf (by positivity) (box_divisors hr hY ha') ?_
  intro g hg
  refine union_with_cost hf (by positivity) (box_choices hr hY ha ha') ?_
  intro A hA
  have ha1 : A ≤ Y := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hA).1
    exact (Nat.sub_le ..).trans ha'
  refine union_with_cost hf (by positivity) (box_divisors hr hY ha1) ?_
  intro G hG
  simpa only [mul_assoc] using oneBox_count (g:=g) (G:=G) hr hY ha hw hA

lemma boxOut_sum {R Y : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y) :
    ((boxOut R Y).card:ℝ)*meetThreshold R Y ≤
      Real.exp (6 * Real.log Y/R)^4 * (5 * Y) * (1+Real.log Y)^2 := by
  have hf : 0 < meetThreshold R Y := Real.exp_pos _
  refine (mul_le_mul_of_nonneg_right (union_sum_real _ _) hf.le).trans ?_
  rw [sum_mul]
  let C := Real.exp (6 * Real.log Y/R)^4 * (5 * Y)
  refine le_trans (b:=∑ x ∈ Icc 1 Y ×ˢ Icc 1 Y, C*((x.1:ℝ)⁻¹*(x.2:ℝ)⁻¹)) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    obtain ⟨ha,hw⟩ := mem_product.mp hx
    exact boxes_count hr hY (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hw).1
  rw [← mul_sum,sum_product]
  simp only [← mul_sum,← sum_mul]
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (inv_interval Y) (inv_interval Y) (by positivity) (by positivity))
    (by unfold C; positivity)
#print axioms boxOut_sum
end OMA.A277312
