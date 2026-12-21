import Certificate

open Set
namespace Tetra

/-- A finite sample in real three-space with arbitrary strict inside/outside labels.
Every realizing tetrahedron can even be required to contain the origin in its interior. -/
def Statement (m : ℕ) : Prop :=
  ∃ X : Finset (ℝ × ℝ × ℝ), X.card = m ∧
    ∀ Y : Set (ℝ × ℝ × ℝ), Y ⊆ (X : Set (ℝ × ℝ × ℝ)) →
      ∃ v : Fin 4 → ℝ × ℝ × ℝ, AffineIndependent ℝ v ∧
        (0 : ℝ × ℝ × ℝ) ∈ interior (convexHull ℝ (range v)) ∧
        Y ⊆ interior (convexHull ℝ (range v)) ∧
        (X : Set (ℝ × ℝ × ℝ)) ∩ convexHull ℝ (range v) = Y

theorem strict_shattering (m : ℕ) (hm : m ≤ 16) : Statement m := by
  classical
  let p := fun i => liftV (points i)
  have inj : Function.Injective p := by
    intro i j h
    apply distinct
    simpa [p, liftV, Prod.ext_iff] using h
  let S := Finset.univ.image p
  have card : S.card = 16 := by
    rw [show S = _ from rfl, Finset.card_image_of_injective _ inj]
    exact Finset.card_fin 16
  obtain ⟨X,sub,sz⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
  refine ⟨X,sz,fun Y hY => ?_⟩
  obtain ⟨v,hv,h0,h⟩ := all_labels (fun i => decide (p i ∈ Y))
  have get (x : E) (hx : x ∈ X) : ∃ i, p i = x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (sub hx)
    exact ⟨i,hi⟩
  have inside : Y ⊆ interior (convexHull ℝ (range v)) := by
    intro x hx
    obtain ⟨i,rfl⟩ := get x (hY hx)
    exact (h i).1 (decide_eq_true hx)
  refine ⟨v,hv,h0,inside,Set.Subset.antisymm ?_ (fun _ hx => ⟨hY hx, interior_subset (inside hx)⟩)⟩
  rintro x ⟨hx,hmem⟩
  obtain ⟨i,rfl⟩ := get x hx
  by_contra hn
  exact (h i).2 (decide_eq_false hn) hmem

theorem sixteen : Statement 16 := strict_shattering 16 le_rfl
theorem fifteen : Statement 15 := strict_shattering 15 (by decide +kernel)

#print axioms sixteen
#print axioms fifteen

end Tetra
