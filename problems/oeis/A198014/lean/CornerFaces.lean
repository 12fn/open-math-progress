import CornerDeletion
import TrimFaces
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem corner_deleted_faces {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) {e : Fin M.size} (he : e∈cornerDeleted M d) :
    e ∈ outside M ∨ e ∈ orbit (face M) (M.flip d) := by
  have hf (x : Fin M.size) := (h.1 x).1
  have ha : face M (M.flip (face M d))=M.flip d := by
    simpa only [Equiv.symm_apply_apply] using inner_face_step_at_degree_two hf h1
  have hb : face M (M.flip (face M (face M d)))=M.flip (face M d) := by
    simpa only [Equiv.symm_apply_apply] using inner_face_step_at_degree_two hf h2
  have hB : (face M).SameCycle (M.flip d) (M.flip (face M d)) := by
    have hh := (Equiv.Perm.SameCycle.refl (face M) (M.flip (face M d))).apply_left
    rwa [ha] at hh
  have hC : (face M).SameCycle (M.flip d) (M.flip (face M (face M d))) := by
    apply hB.trans
    have hh := (Equiv.Perm.SameCycle.refl (face M) (M.flip (face M (face M d)))).apply_left
    rwa [hb] at hh
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union] at he
  rcases he with he | he
  · exact Or.inl (corner_edges_outside hd he)
  · right
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    simp only [cornerBoundaryEdges,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact self_mem_orbit _ _
    · exact mem_orbit.mpr hB
    · exact mem_orbit.mpr hC

theorem corner_other_face_retained {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) {F : Finset (Fin M.size)}
    (hF : F∈inside M) (hne : F≠orbit (face M) (M.flip d)) {e : Fin M.size} (he : e∈F) :
    e∉cornerDeleted M d := by
  intro hdel
  rcases corner_deleted_faces h hd h1 h2 hdel with ho | ho
  · have hdis := orbits_disjoint (face M) (Finset.mem_of_mem_erase hF)
      (orbit_mem_orbits (face M) M.root) (Finset.ne_of_mem_erase hF)
    exact Finset.disjoint_left.mp hdis he ho
  · have hdis := orbits_disjoint (face M) (Finset.mem_of_mem_erase hF)
      (orbit_mem_orbits (face M) (M.flip d)) hne
    exact Finset.disjoint_left.mp hdis he ho

theorem deleteCornerMap_other_face_card {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2)
    (e : Fin (deleteCornerMap h hd).size)
    (hF : orbit (face M) (trimDart M (cornerDeleted M d) e)∈inside M)
    (hne : orbit (face M) (trimDart M (cornerDeleted M d) e)≠orbit (face M) (M.flip d)) :
    (orbit (face (deleteCornerMap h hd)) e).card=
      (orbit (face M) (trimDart M (cornerDeleted M d) e)).card := by
  unfold deleteCornerMap
  apply trimMap_face_card
  exact fun a ha => corner_other_face_retained h hd h1 h2 hF hne ha

end OMA.A198014Work
