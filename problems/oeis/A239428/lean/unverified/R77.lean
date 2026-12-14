import Bundle2
namespace A239428.Valley
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem advance {x : ℕ} (hx : (intervalCount x).Prime) (d : ℕ) :
    ∃ i ≤ d, (∀ j ≤ i, (intervalCount (x+j)).Prime) ∧ (i=d ∨ endsAt (x+i)) := by
  induction d with
  | zero => exact ⟨0,le_rfl,by simpa,Or.inl rfl⟩
  | succ d ih =>
    obtain ⟨i,hi,hg,he⟩ := ih
    rcases he with h|h
    · subst i
      by_cases hc : (intervalCount (x+d+1)).Prime
      · refine ⟨d+1,le_rfl,?_,Or.inl rfl⟩
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with he|he
        · rwa [he,← add_assoc]
        · exact hg j (by omega)
      · exact ⟨d,by omega,hg,Or.inr ⟨hg _ le_rfl,hc⟩⟩
    · exact ⟨i,by omega,hg,Or.inr h⟩

noncomputable def extended (m d : ℕ) :=
  (range (d+1)).biUnion fun i => (ordered (m+d)).image (·-i)

theorem cover (m d : ℕ) :
    ordered m ⊆ extended m d ∪
      ((range d ×ˢ range d).filter (fun z => z.1+z.2<d)).biUnion
        (fun z => (ends (m+z.1+z.2)).image (·-z.1)) := by
  intro x hx
  obtain ⟨hx,hy⟩ := mem_ordered.mp hx
  have := pos_of_good hy
  obtain ⟨i,hi,ha,h₁⟩ := advance hx d
  obtain ⟨j,hj,hb,h₂⟩ := advance hy d
  by_cases ht : d ≤ i+j
  · apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨x+i,?_,by omega⟩⟩
    apply mem_ordered.mpr
    rw [show m+d-(x+i)=m-x+(d-i) by omega]
    exact ⟨ha _ le_rfl,hb _ (by omega)⟩
  · apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
      mem_range.mpr (by dsimp;omega)⟩,Nat.lt_of_not_ge ht⟩,
      mem_image.mpr ⟨x+i,?_,by dsimp;omega⟩⟩
    have h₃ := h₁.resolve_left (by omega)
    have h₄ := h₂.resolve_left (by omega)
    change x+i ∈ ends (m+i+j)
    rw [ends,mem_filter,mem_ordered,show m+i+j-(x+i)=m-x+j by omega]
    exact ⟨⟨h₃.1,h₄.1⟩,h₃,h₄⟩
end A239428.Valley
