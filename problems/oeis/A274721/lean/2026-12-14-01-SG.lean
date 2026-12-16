import SF
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem selected_card {f : Col l ↪ Row k (D+4)}
    (hs : Set.range (keep k D) ⊆ Set.range f) (he : 2*k+D+2=2*l) :
    (selected f).card = D+2 := by
  let T := Finset.univ.filter (fun i => ¬ weighted (f i) = true)
  have h : T.image f = Finset.univ.image (Sum.inl : Fin (2*k) → Row k (D+4)) := by
    ext j
    simp only [T,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    cases j with
    | inl j =>
      obtain ⟨i,hi⟩ := hs (show Sum.inl j ∈ Set.range (keep k D) from ⟨Sum.inl j,rfl⟩)
      exact iff_of_true ⟨i,by rw [hi]; exact Bool.false_ne_true,hi⟩ ⟨j,rfl⟩
    | inr j =>
      constructor
      · rintro ⟨i,h,hj⟩
        rw [hj] at h
        exact (h rfl).elim
      · rintro ⟨i,h⟩
        contradiction
  have ht : T.card = 2*k := by
    rw [← Finset.card_image_of_injective T f.injective,h,
      Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ,Fintype.card_fin]
  have hh : (selected f).card + T.card = Fintype.card (Col l) :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) _ |>.trans Finset.card_univ
  rw [ht] at hh
  simp only [Col,Fintype.card_sum,Fintype.card_fin] at hh
  omega

end
end OMA.A274721.Interpolation.Prefix
