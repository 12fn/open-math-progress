import R77
namespace A239428.Valley
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem last_end {m d : ℕ} (hd : 0 < d) :
    ∃ i < d, (ordered m).card ≤
      (d+1)*(ordered (m+d)).card + d^2*(ends (m+i)).card := by
  obtain ⟨i,hi,he⟩ := exists_max_image (range d) (fun i => (ends (m+i)).card)
    (by simp [hd.ne'])
  refine ⟨i,mem_range.mp hi,?_⟩
  have h₁ : (extended m d).card ≤ (d+1)*(ordered (m+d)).card := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum (fun j _ => card_image_le (f := fun x : ℕ => x-j)
      (s := ordered (m+d))))
    rw [sum_const,smul_eq_mul,card_range]
  apply le_trans (card_le_card (cover m d))
  apply le_trans (card_union_le ..)
  apply Nat.add_le_add h₁
  apply le_trans card_biUnion_le
  let H := (range d ×ˢ range d).filter (fun z => z.1+z.2<d)
  have h₂ : H.card ≤ d^2 := by
    apply le_trans (card_le_card (filter_subset ..))
    rw [card_product,card_range,sq]
  have h₃ (z) (hz : z ∈ H) :
      ((ends (m+z.1+z.2)).image (·-z.1)).card ≤ (ends (m+i)).card := by
    rw [add_assoc]
    exact card_image_le.trans (he _ (mem_range.mpr (mem_filter.mp hz).2))
  apply le_trans (sum_le_card_nsmul H _ _ h₃)
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ h₂

theorem low_tail {m d v : ℕ} (hd : 0 < d) (hv : d ≤ v) (hh : a (m+d) ≤ 1) :
    ∃ i < d, (ordered m).card ≤ 2*(v+1) + v^2*(ends (m+i)).card := by
  obtain ⟨i,hi,he⟩ := last_end (m := m) hd
  refine ⟨i,hi,he.trans (Nat.add_le_add ?_ ?_)⟩
  · rw [mul_comm 2]
    exact Nat.mul_le_mul (by omega) (ordered_small hh)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _)
end A239428.Valley
