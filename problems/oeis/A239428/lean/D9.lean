import D8
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem onto (n d : ℕ) : (records n d).image start = ordered (n-d) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact valid _ he
  intro z hz
  obtain ⟨hx,hy⟩ := mem_ordered.mp hz
  have := pos_of_good hy
  obtain ⟨a,ha,h₁,h₂⟩ := Valley.advance hx d
  obtain ⟨b,hb,h₃,h₄⟩ := Valley.advance hy (d-a)
  let i := d-a-b
  have hi : i ≤ d := by unfold i; omega
  have he : n-i-(z+a) = n-d-z+b := by unfold i; omega
  have ht : d-i-a=b := by unfold i; omega
  refine mem_image.mpr ⟨⟨i,z+a,a⟩,mem_records.mpr ⟨hi,?_,?_⟩,Nat.add_sub_cancel _ _⟩
  · rw [mem_sites,mem_ordered,he]
    refine ⟨⟨h₁ a le_rfl,h₃ b le_rfl⟩,?_⟩
    by_cases h : i=0
    · exact Or.inl h
    · unfold i at h
      exact Or.inr ⟨h₂.resolve_left (by omega),h₄.resolve_left (by omega)⟩
  · rw [mem_choices,ht,he]
    refine ⟨by unfold i;omega,deep_of_forward h₁,deep_of_forward h₃,?_⟩
    exact h₂.imp_left (fun h => by unfold i;omega)

noncomputable def term (n d i : ℕ) : ℕ :=
  ∑ x ∈ sites n i, (choices (n-i) (d-i) x).card
noncomputable def past (n d : ℕ) := ∑ i ∈ Icc 1 d, term n d i
noncomputable def alive (n d : ℕ) := ∑ x ∈ ordered n, (choices n d x).card

theorem partition (n d : ℕ) :
    (ordered (n-d)).card = alive n d + past n d := by
  rw [← onto n d,card_image_of_injOn (injective n d)]
  simp only [records,card_sigma]
  change (∑ i ∈ range (d+1), term n d i) = _
  have he : range (d+1) = insert 0 (Icc 1 d) := by
    ext i
    simp only [mem_insert,mem_range,mem_Icc]
    omega
  rw [he,sum_insert (by simp),past]
  simp [term,sites,alive]

end A239428.Runs
