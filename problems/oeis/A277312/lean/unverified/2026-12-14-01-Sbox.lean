import Sweight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def meetThreshold (R Y : ℕ) := Real.exp (40 * Real.log Y/R)

noncomputable def oneBox (R Y a w g A G : ℕ) :=
  let b := a + g*G*w
  let F := meetThreshold R Y
  if b ≤ Y ∧ F ≤ g ∧ F*a*b ≤ (g:ℝ)*Y then
    ((lineChoices b).filter fun B => Nat.gcd A B = G).biUnion fun B => meets Y a b A B
  else ∅

noncomputable def boxes (R Y a w : ℕ) :=
  a.divisors.biUnion fun g => (lineChoices a).biUnion fun A =>
    A.divisors.biUnion fun G => oneBox R Y a w g A G

noncomputable def boxOut (R Y : ℕ) :=
  (Icc 1 Y ×ˢ Icc 1 Y).biUnion fun x : ℕ × ℕ => boxes R Y x.1 x.2

lemma union_with_cost {α : Type*} {s : Finset α} {f : α → Finset ℕ} {F B C : ℝ}
    (hf : 0 < F) (hb : 0 ≤ B) (hc : (s.card:ℝ) ≤ C)
    (h : ∀ x ∈ s, ((f x).card:ℝ)*F ≤ B) :
    ((s.biUnion f).card:ℝ)*F ≤ C*B := by
  refine (mul_le_mul_of_nonneg_right (union_sum_real s f) hf.le).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hb)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

lemma box_divisors {R Y n : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y)
    (hn : n ≤ Y) :
    (n.divisors.card:ℝ) ≤ Real.exp (6 * Real.log Y/R) := by
  have hy : 1 ≤ Y := by have := level_ge R; have := block_lower hr; omega
  exact divisors_budget hr hY (hn.trans (Nat.le_self_pow (by decide) Y))

lemma box_choices {R Y a : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y)
    (ha : 0 < a) (ha' : a ≤ Y) :
    ((lineChoices a).card:ℝ) ≤ Real.exp (6 * Real.log Y/R) := by
  refine (Nat.cast_le.mpr ((card_filter_le ..).trans card_image_le)).trans ?_
  exact box_divisors hr hY ((lam_le_self ha).trans ha')

lemma oneBox_count {R Y a w g A G : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y)
    (ha : 0 < a) (hw : 0 < w) (hA : A ∈ lineChoices a) :
    ((oneBox R Y a w g A G).card:ℝ)*meetThreshold R Y ≤
      Real.exp (6 * Real.log Y/R) * (5 * (Y:ℝ) * ((a:ℝ)⁻¹ * (w:ℝ)⁻¹)) := by
  let b := a + g*G*w
  have hf : 0 < meetThreshold R Y := Real.exp_pos _
  unfold oneBox
  dsimp only
  split
  · next h =>
      refine union_with_cost hf (by positivity)
        ((Nat.cast_le.mpr (card_filter_le ..)).trans (box_choices hr hY (by omega) h.1)) ?_
      intro B hB
      obtain ⟨hB,he⟩ := mem_filter.mp hB
      exact meets_weight ha hw (mem_filter.mp hA).2 (mem_filter.mp hB).2
        (by rw [he]; omega) hf h.2.1 h.2.2
  · rw [card_empty,Nat.cast_zero,zero_mul]
    positivity
#print axioms oneBox_count
end OMA.A277312
