import SH
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

def last (k D : ℕ) : Fin 4 ↪ Row k (D+4) where
  toFun j := .inr ⟨D+j.val,by omega⟩
  inj' := by
    intro i j h
    have a := congrArg (@Fin.val (D+4)) (Sum.inr.inj h)
    exact Fin.ext (Nat.add_left_cancel a)

def rows (k D : ℕ) (t : Finset (Fin 4)) : Set (Row k (D+4)) :=
  Set.range (keep k D) ∪ last k D '' (↑t : Set (Fin 4))

theorem rows_card (k D : ℕ) (t : Finset (Fin 4)) :
    (rows k D t).ncard = 2*k+D+t.card := by
  have hd : Disjoint (Set.range (keep k D)) (last k D '' (↑t : Set (Fin 4))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,_,h⟩
    cases i with
    | inl i => contradiction
    | inr i =>
      have a : D+j.val = i.val := congrArg (@Fin.val (D+4)) (Sum.inr.inj h)
      omega
  rw [rows,Set.ncard_union_eq hd,Set.ncard_range_of_injective (keep k D).injective,
    Set.ncard_image_of_injective _ (last k D).injective,Set.ncard_coe_finset]
  simp [Row,Nat.card_eq_fintype_card]

def choices : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2

theorem choices_card : choices.card = 6 := by
  rw [choices,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  decide

theorem classify {f : Col l ↪ Row k (D+4)}
    (hs : Set.range (keep k D) ⊆ Set.range f) (he : 2*k+D+2=2*l) :
    ∃ t ∈ choices, Set.range f = rows k D t := by
  classical
  let t := Finset.univ.filter fun i : Fin 4 => last k D i ∈ Set.range f
  have ht : ∀ i, i ∈ t ↔ last k D i ∈ Set.range f := by simp [t]
  have eq : Set.range f = rows k D t := by
    apply Set.Subset.antisymm _ (Set.union_subset hs ?_)
    · rintro (i|j) h
      · exact Or.inl ⟨Sum.inl i,rfl⟩
      by_cases hj : j.val < D
      · exact Or.inl ⟨Sum.inr ⟨j.val,hj⟩,rfl⟩
      let i : Fin 4 := ⟨j.val-D,by omega⟩
      have hi : last k D i = Sum.inr j := congrArg Sum.inr (Fin.ext (Nat.add_sub_of_le (by omega)))
      exact Or.inr ⟨i,(ht i).mpr (hi.symm ▸ h),hi⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact (ht i).mp hi
  refine ⟨t,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,eq⟩
  have e := congrArg Set.ncard eq
  rw [rows_card,Set.ncard_range_of_injective f.injective,Nat.card_eq_fintype_card] at e
  simp only [Col,Fintype.card_sum,Fintype.card_fin] at e
  omega

end
end OMA.A274721.Interpolation.Prefix
