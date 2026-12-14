import J97
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def losers (A B : Finset ℕ) (D : ℕ) := A.filter fun x => D < (neighbors A B x).card

theorem degree_sum (A B : Finset ℕ) (hz : 0 ∉ B) :
    (∑ x ∈ A, (neighbors A B x).card) ≤
      A.card+2*∑ d ∈ B, (Moment.rows A d).card := by
  let P := (A ×ˢ A).filter fun z => z.2=z.1 ∨ z.2-z.1 ∈ B ∨ z.1-z.2 ∈ B
  have he : P.card = ∑ x ∈ A, (neighbors A B x).card := by
    simp only [P,neighbors,card_eq_sum_ones,sum_filter,sum_product]
  rw [← he]
  let W := B.biUnion fun d => (Moment.rows A d).image (fun x => (x,x+d))
  have hs : P ⊆ A.image (fun x => (x,x)) ∪ (W ∪ W.image Prod.swap) := by
    rintro ⟨x,y⟩ h
    simp only [P,mem_filter,mem_product] at h
    obtain ⟨⟨hx,hy⟩,h⟩ := h
    by_cases e : x=y
    · subst y
      exact mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩)
    apply mem_union_right
    rcases h with h|h|h
    · exact (e h.symm).elim
    · have ht : x ≤ y := by by_contra! h';exact hz (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
      exact mem_union_left _ (mem_biUnion.mpr ⟨_,h,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨hx,by rwa [Nat.add_sub_of_le ht]⟩,by rw [Nat.add_sub_of_le ht]⟩⟩)
    · have ht : y ≤ x := by by_contra! h';exact hz (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
      exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_biUnion.mpr ⟨_,h,mem_image.mpr
        ⟨y,mem_filter.mpr ⟨hy,by rwa [Nat.add_sub_of_le ht]⟩,by rw [Nat.add_sub_of_le ht]⟩⟩,rfl⟩)
  have hw : W.card ≤ ∑ d ∈ B, (Moment.rows A d).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le
    ((card_union_le ..).trans (Nat.add_le_add hw (card_image_le.trans hw)))))

theorem losers_bound (A : Finset ℕ) (hz : 0 ∉ B) (D : ℕ) :
    (losers A B D).card*(D+1) ≤ A.card+2*∑ d ∈ B, (Moment.rows A d).card := by
  apply le_trans _ (degree_sum A B hz)
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum (fun x hx => (mem_filter.mp hx).2 : ∀ x ∈ losers A B D,
    D+1 ≤ (neighbors A B x).card)).trans
      (sum_le_sum_of_subset (filter_subset ..))

end
end A239428.Thin
