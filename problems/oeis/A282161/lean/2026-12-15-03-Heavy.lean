import Energy
namespace A282161.Box
open Finset

def fiber (S : Finset Triple) (z : ℕ) := S.filter fun v => W v=z
lemma cs (S : Finset Triple) (Z : Finset ℕ) :
    (∑ z ∈ Z, (fiber S z).card)^2 ≤ Z.card*(collisions S).card := by
  have h : (∑ z ∈ Z, (fiber S z).card^2) ≤ (collisions S).card := by
    let E := (collisions S).filter fun v => W v.1 ∈ Z
    have hE : Set.MapsTo (fun v : Two => W v.1) (↑E) (↑Z) :=
      fun _ h => (mem_filter.mp h).2
    refine le_trans ?_ (card_le_card (filter_subset _ _ : E ⊆ collisions S))
    rw [card_eq_sum_card_fiberwise hE]
    apply sum_le_sum
    intro z hz
    rw [sq,← card_product]
    apply card_le_card
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    obtain ⟨hv₁,hv₁'⟩ := mem_filter.mp h₁
    obtain ⟨hv₂,hv₂'⟩ := mem_filter.mp h₂
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv₁,hv₂⟩,
      hv₁'.trans hv₂'.symm⟩,hv₁'.symm ▸ hz⟩,hv₁'⟩
  exact (sq_sum_le_card_mul_sum_sq.trans (by
    rw [Nat.cast_id]; exact Nat.mul_le_mul_left _ h))

def many (S : Finset Triple) (T : ℕ) :=
  (S.image W).filter fun z => T ≤ 600000000*(fiber S z).card

lemma mass {T : ℕ} {S : Finset Triple} (hS : S.card = T^5)
    (hW : (S.image W).card ≤ 300000000*T^4) :
    T^5 ≤ 2*∑ z ∈ many S T, (fiber S z).card := by
  let P := fun z => T ≤ 600000000*(fiber S z).card
  let Y := (S.image W).filter (fun z => ¬P z)
  have he : (∑ z ∈ many S T, (fiber S z).card)+(∑ z ∈ Y, (fiber S z).card)=T^5 := by
    rw [← hS]
    change (∑ z ∈ (S.image W).filter P, (fiber S z).card)+_=_
    rw [sum_filter_add_sum_filter_not]
    exact (card_eq_sum_card_fiberwise (show Set.MapsTo W ↑S ↑(S.image W)
      from fun v h => mem_image_of_mem _ h)).symm
  have hY : Y.card ≤ 300000000*T^4 := (card_le_card (filter_subset _ _)).trans hW
  have h : 600000000*(∑ z ∈ Y, (fiber S z).card) ≤ 300000000*T^5 := by
    rw [mul_sum,show 300000000*T^5=300000000*T^4*T by ring]
    refine (sum_le_card_nsmul _ _ T ?_).trans ?_
    · exact fun z hz => le_of_not_ge (mem_filter.mp hz).2
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right T hY
  omega

lemma many_count {T : ℕ} (ht : 0<T) {S : Finset Triple} (hS : S.card = T^5)
    (hW : (S.image W).card ≤ 300000000*T^4)
    (hE : (collisions S).card ≤ 10^20*T^6) :
    T^4 ≤ 4*10^20*(many S T).card := by
  have h := Nat.pow_le_pow_left (mass hS hW) 2
  rw [mul_pow] at h
  have h' := (cs S (many S T)).trans (Nat.mul_le_mul_left _ hE)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<T^6)
  calc
    _ = (T^5)^2 := by ring
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ h'
    _ = _ := by ring
end A282161.Box
