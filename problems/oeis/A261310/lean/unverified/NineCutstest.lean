import OverlapProduct
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}


def spare (b n : ℕ) (E : Finset ℕ) := X b - 2^20*kept E b n

def largeCuts (b n : ℕ) (E : Finset ℕ) :=
  (events b n ∩ E).filter (fun i => spare b n E < 2^20*E.card*g i)

theorem cut_rest (b n : ℕ) (E : Finset ℕ) :
    2^20 * kept (largeCuts b n E) b n ≤ spare b n E + 2^20 * kept E b n := by
  let U := events b n \ largeCuts b n E
  rw [kept_complement,←sum_inter_add_sum_sdiff U E g,mul_add]
  apply Nat.add_le_add
  · by_cases he : E.card=0
    · simp [card_eq_zero.mp he]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero he)
    rw [←mul_assoc,mul_comm E.card, mul_sum]
    have hv : ∑ i ∈ U ∩ E, 2^20*E.card*g i ≤ ∑ _i ∈ U ∩ E, spare b n E := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hu,he⟩ := mem_inter.mp hi
      obtain ⟨hi,hv⟩ := mem_sdiff.mp hu
      exact le_of_not_gt fun hh => hv (mem_filter.mpr ⟨mem_inter.mpr ⟨hi,he⟩,hh⟩)
    apply hv.trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  rw [kept_complement]
  apply Nat.mul_le_mul_left
  apply sum_le_sum_of_subset
  exact fun _ hi => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩

theorem Cycle.nine_cuts (h : Cycle b n) (hc : ¬(X n).Prime) (hz : 0 < spare b n E) :
    9 ≤ (largeCuts b n E).card := by
  by_contra! hv
  have hh := (h.eight_mass hc (show (largeCuts b n E).card ≤ 8 by omega)).trans_le
    (cut_rest b n E)
  unfold spare at hh hz
  omega

end ZeroSpacing

