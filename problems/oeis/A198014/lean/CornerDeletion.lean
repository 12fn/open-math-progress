import TrimMap
import RimExact
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def cornerBoundaryEdges (M : MapData) (d : Fin M.size) : Finset (Fin M.size) := {d,face M d,face M (face M d)}
noncomputable def cornerDeleted (M : MapData) (d : Fin M.size) : List (Fin M.size) :=
  ((cornerBoundaryEdges M d) ∪ (cornerBoundaryEdges M d).image M.flip).toList

theorem outside_flip_not_outside {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.flip d ∉ outside M := by
  intro he
  exact edge_faces_distinct h d ((mem_orbit.mp hd).symm.trans (mem_orbit.mp he))

theorem corner_edges_outside {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    cornerBoundaryEdges M d ⊆ outside M := by
  intro e he
  simp only [cornerBoundaryEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact hd
  · exact outside_apply hd
  · exact outside_apply (outside_apply hd)

theorem corner_deleted_flip {M : MapData} (hf : ∀ e, M.flip (M.flip e)=e) (d e : Fin M.size) :
    M.flip e ∈ cornerDeleted M d ↔ e ∈ cornerDeleted M d := by
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (he | ⟨a,ha,he⟩)
    · exact Or.inr ⟨M.flip e,he,hf e⟩
    · exact Or.inl (M.flip.injective he ▸ ha)
  · rintro (he | ⟨a,ha,rfl⟩)
    · exact Or.inr ⟨e,he,rfl⟩
    · exact Or.inl (by rwa [hf])

theorem corner_edges_card {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : (cornerBoundaryEdges M d).card=3 := by
  have h01 : d≠face M d := (outside_pow_ne h hd (by decide : 0<1) (by omega)).symm
  have h02 : d≠face M (face M d) := (outside_pow_ne h hd (by decide : 0<2) (by omega)).symm
  have h12 : face M d≠face M (face M d) := fun hh => h01 ((face M).injective hh)
  simp [cornerBoundaryEdges,h01,h02,h12]

theorem corner_deleted_card {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : (cornerDeleted M d).toFinset.card=6 := by
  have hdis : Disjoint (cornerBoundaryEdges M d) ((cornerBoundaryEdges M d).image M.flip) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    exact outside_flip_not_outside h (corner_edges_outside hd ha) (corner_edges_outside hd he)
  simp only [cornerDeleted,Finset.toList_toFinset,Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ M.flip.injective,corner_edges_card h hd]

theorem corner_deleted_root_retained {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : (face M^3) d ∉ cornerDeleted M d := by
  intro hh
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union] at hh
  rcases hh with hh | hh
  · simp only [cornerBoundaryEdges,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh | hh | hh
    · exact outside_pow_ne h hd (by decide : 0<3) (by omega) hh
    · have hhe : (face M^2) d=d := by
        apply (face M).injective
        exact hh
      exact outside_pow_ne h hd (by decide : 0<2) (by omega) hhe
    · have hhe : face M d=d := by
        apply (face M^2).injective
        exact hh
      exact outside_pow_ne h hd (by decide : 0<1) (by omega) hhe
  · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hh
    exact outside_flip_not_outside h (corner_edges_outside hd he)
      (heq ▸ mem_orbit.mpr (mem_orbit.mp hd).pow_right)

noncomputable def deleteCornerMap {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : MapData :=
  trimMap M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d)
    ⟨(face M^3) d,corner_deleted_root_retained h hd⟩

theorem deleteCornerMap_size {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : (deleteCornerMap h hd).size=M.size-6 := by
  rw [deleteCornerMap,trimMap_size,corner_deleted_card h hd]

end OMA.A198014Work
