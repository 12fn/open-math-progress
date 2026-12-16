import SD
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem minor_extending {m r u : Type} [Fintype m] [DecidableEq m] [Fintype r]
    (A : Matrix r m GaussianInt) (e : u ↪ r)
    (hi : ∀ v, (A.map ι).mulVec v = 0 → v = 0)
    (hl : LinearIndependent ℂ ((A.map ι).row ∘ e)) :
    ∃ f : m ↪ r, Set.range e ⊆ Set.range f ∧ (A.submatrix f id).det ≠ 0 := by
  classical
  let B := A.map ι
  have inj : Function.Injective B.mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply hi
    rw [Matrix.mulVec_sub,show (A.map ι).mulVec x = _ from h,sub_self]
  have hs : LinearIndepOn ℂ B.row (Set.range e) :=
    (linearIndepOn_range_iff e.injective _).mpr hl
  let sub := Set.subset_univ (Set.range e)
  let S := hs.extend sub
  have hS : Set.range e ⊆ S := hs.subset_extend sub
  have li : LinearIndependent ℂ (B.row ∘ (Subtype.val : S → r)) :=
    hs.linearIndepOn_extend sub
  have H : Submodule.span ℂ (Set.range (B.row ∘ (Subtype.val : S → r))) =
      Submodule.span ℂ (Set.range B.row) := by
    rw [Set.range_comp,Subtype.range_coe]
    simpa using hs.span_image_extend_eq_span_image sub
  have cc : Fintype.card m = Fintype.card S := by
    rw [← finrank_span_eq_card li,H,← Matrix.rank_eq_finrank_span_row,
      Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card (Matrix.mulVec_injective_iff.mp inj)]
  let f := Fintype.equivOfCardEq cc
  let g : m ↪ r := ⟨Subtype.val ∘ f,Subtype.val_injective.comp f.injective⟩
  have t : IsUnit (B.submatrix g id) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (li.comp f f.injective)
  have b := (Matrix.isUnit_iff_isUnit_det _).mp t
  refine ⟨g,?_,fun z => b.ne_zero ?_⟩
  · intro j hj
    obtain ⟨i,h⟩ := f.surjective (⟨j,hS hj⟩ : S)
    exact ⟨i,congrArg Subtype.val h⟩
  · have a := congrArg ι z
    rw [RingHom.map_det,map_zero] at a
    exact a

end
end OMA.A274721.Interpolation.Prefix
