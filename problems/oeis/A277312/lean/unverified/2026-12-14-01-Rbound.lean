import Rlist
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma sq_row_card {H d B : ℕ} (hd : 0 < d) (f : ℕ → ℕ → ℕ) :
    (((Icc 1 (H/d)).biUnion fun j => (range (B/(d*j))).image (f j)).card : ℝ)
      ≤ (B:ℝ) * (d:ℝ)⁻¹ * (1 + Real.log H) := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_interval H)
    (by positivity : 0 ≤ (B:ℝ) * (d:ℝ)⁻¹))
  rw [mul_sum]
  refine sum_le_sum_of_subset_of_nonneg (s:=Icc 1 (H/d)) ?_ ?_ |>.trans' ?_
  · exact Icc_subset_Icc le_rfl (Nat.div_le_self ..)
  · intros; positivity
  · refine sum_le_sum fun j hj => ?_
    have hj' : 0 < j := (mem_Icc.mp hj).1
    refine (Nat.cast_le.mpr (card_image_le.trans (card_range _).le)).trans ?_
    rw [mul_assoc,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < ↑(d*j))).mpr
    exact_mod_cast Nat.div_mul_le_self B (d*j)

theorem sqList_bound (p : ℕ) :
    ((sqList p).card : ℝ) ≤ (sqBudget p : ℝ) * (1+Real.log (2*p).sqrt)^2 := by
  let H := (2*p).sqrt
  unfold sqList
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun d hd => sq_row_card (H:=H) (B:=sqBudget p)
    (d:=d) (mem_Icc.mp hd).1 (sqDecode p d))).trans ?_
  rw [← sum_mul,← mul_sum,sq,← mul_assoc]
  have hi := inv_interval H
  have h0 : 0 ≤ 1+Real.log H := le_trans (sum_nonneg fun _ _ => by positivity) hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) h0

theorem sqList_exact {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    belowSquare p = (sqList p).filter fun k => k < p^2 ∧ k - carmichael k = p := by
  ext k
  simp only [belowSquare,mem_filter,mem_range]
  exact ⟨fun h => ⟨sqList_complete hp hp2 h.1 h.2,h⟩,And.right⟩
#print axioms sqList_bound
end OMA.A277312
