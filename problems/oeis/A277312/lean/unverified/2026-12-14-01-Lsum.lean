import Lbound
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def isolated (R Y : ℕ) :=
  (Icc 1 Y).biUnion fun u => (roomTags R Y).biUnion fun a =>
    (roomTags R Y).biUnion fun b => loneOutputs Y u a b

lemma union_sum_real {α : Type*} (s : Finset α) (f : α → Finset ℕ) :
    ((s.biUnion f).card:ℝ) ≤ ∑ a ∈ s, ((f a).card:ℝ) := by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

lemma isolated_sum (R Y : ℕ) {B : ℝ} (hb : 0 < B) :
    let M := ∑ a ∈ roomTags R Y, tagWeight Y a
    let N := ∑ a ∈ roomTags R Y, invTag a
    ((isolated R Y).card:ℝ) ≤ Y * (∑ u ∈ Icc 1 Y, (u:ℝ)⁻¹) *
      (2 * M * N + B * N * M + M * M/B) := by
  dsimp only
  unfold isolated
  refine (union_sum_real _ _).trans ?_
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro u hu
  refine (union_sum_real _ _).trans ?_
  have ha (a : ℕ × ℕ) (_ : a ∈ roomTags R Y) :
      (((roomTags R Y).biUnion fun b => loneOutputs Y u a b).card:ℝ) ≤
      ∑ b ∈ roomTags R Y, (Y:ℝ)* (u:ℝ)⁻¹ *
        (2 * tagWeight Y a * invTag b + B * invTag a * tagWeight Y b +
        tagWeight Y a * tagWeight Y b/B) :=
    (union_sum_real _ _).trans (sum_le_sum fun b _ => row_bound a b
      (show 1 ≤ u from (mem_Icc.mp hu).1) hb)
  refine (sum_le_sum ha).trans ?_
  simp only [sum_add_distrib,← mul_sum,← sum_mul,← sum_div,le_refl]
#print axioms isolated_sum
end OMA.A277312
