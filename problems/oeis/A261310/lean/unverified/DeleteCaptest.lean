import CutTest
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}


theorem expensive_inside (hr : 24*kept E b n ≤ B b) (ht : 1 ≤ t) :
    aboveSize b n (t*B b) ⊆ E := by
  intro i hi
  by_contra h
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  have hv : g i ≤ kept E b n := by
    rw [kept_complement]
    exact single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hi,h⟩)
  have := Nat.le_mul_of_pos_left (B b) ht
  omega

theorem deleted_cap (hr : 24*kept E b n ≤ B b) (ht : 1 ≤ t) :
    kept (aboveSize b n (t*B b)) b n + highCount b n t*(t*B b) ≤
    E.card*(t*B b) + kept E b n := by
  let F := aboveSize b n (t*B b)
  let L := events b n \ F
  have hu : ∑ i ∈ L ∩ E, g i ≤ (E \ F).card*(t*B b) := by
    apply le_trans (b:=∑ _i ∈ L ∩ E, t*B b)
    · apply sum_le_sum
      intro i hi
      obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_inter.mp hi).1
      exact le_of_not_gt fun hv => hf (mem_filter.mpr ⟨he,hv⟩)
    rw [sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hb,(mem_sdiff.mp ha).2⟩
  have hv : ∑ i ∈ L \ E, g i ≤ kept E b n := by
    rw [kept_complement]
    apply sum_le_sum_of_subset
    exact fun _ hi => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩
  have hm : ((E \ F).card + highCount b n t)*(t*B b) = E.card*(t*B b) := by
    rw [highCount,card_sdiff_add_card_eq_card (expensive_inside hr ht)]
  rw [kept_complement,←sum_inter_add_sum_sdiff L E g]
  rw [add_mul] at hm
  omega

end ZeroSpacing

