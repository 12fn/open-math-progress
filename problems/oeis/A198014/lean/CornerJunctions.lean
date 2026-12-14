import CornerFaces
import NoChords
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem corner_deleted_neither_outside {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d e : Fin M.size} (hd : d∈outside M) (he : e∉outside M) (hef : M.flip e∉outside M) :
    e∉cornerDeleted M d := by
  intro hh
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union] at hh
  rcases hh with hh | hh
  · exact he (corner_edges_outside hd hh)
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hh
    rw [(h.1 a).1] at hef
    exact hef (corner_edges_outside hd ha)

theorem corner_spokes_retained {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    {d e : Fin M.size} (hd : d∈outside M) (he : e∈outside M) (he3 : degree M e=3) :
    M.turn e∉cornerDeleted M d ∧ M.flip (M.turn e)∉cornerDeleted M d := by
  have hs : M.turn e∉outside M := turn_outside_not_outside h he
  have hsf : M.flip (M.turn e)∉outside M := by
    intro hh
    exact patch_spoke_ends_interior h hn he he3 _ hh (Equiv.Perm.SameCycle.refl _ _)
  exact ⟨corner_deleted_neither_outside h hd hs hsf,
    corner_deleted_neither_outside h hd hsf (by rwa [(h.1 (M.turn e)).1])⟩

theorem deleteCornerMap_first_junction {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (hd3 : degree M d=3) (z : Fin (deleteCornerMap h hd).size)
    (hz : face M (trimDart M (cornerDeleted M d) z)=d) :
    trimDart M (cornerDeleted M d) (face (deleteCornerMap h hd) z)=M.turn d := by
  have hdel : face M (trimDart M (cornerDeleted M d) z)∈cornerDeleted M d := by
    rw [hz]
    simp [cornerDeleted,cornerBoundaryEdges]
  have hkeep : M.turn (face M (trimDart M (cornerDeleted M d) z))∉cornerDeleted M d := by
    rw [hz]
    exact (corner_spokes_retained h hn hd hd hd3).1
  unfold deleteCornerMap
  rw [trimDart_face_skip_one M (cornerDeleted M d) _ _ z hdel hkeep,hz]

theorem deleteCornerMap_second_junction {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) {d : Fin M.size} (hd : d∈outside M)
    (he3 : degree M ((face M^3) d)=3) (z : Fin (deleteCornerMap h hd).size)
    (hz : trimDart M (cornerDeleted M d) z=M.flip (M.turn ((face M^3) d))) :
    trimDart M (cornerDeleted M d) (face (deleteCornerMap h hd) z)=(face M^3) d := by
  have hf (a : Fin M.size) := (h.1 a).1
  have heq : face M (trimDart M (cornerDeleted M d) z)=M.flip (face M (face M d)) := by
    rw [hz]
    change M.turn (M.flip (M.flip (M.turn ((face M^3) d))))=M.flip (face M (face M d))
    rw [hf,← degree_three_inverse he3,flip_before_face]
    rfl
  have hdel : face M (trimDart M (cornerDeleted M d) z)∈cornerDeleted M d := by
    rw [heq]
    apply List.mem_toFinset.mp
    simp only [cornerDeleted,Finset.toList_toFinset,Finset.mem_union]
    right
    exact Finset.mem_image.mpr ⟨face M (face M d),by simp [cornerBoundaryEdges],rfl⟩
  have hnext : M.turn (face M (trimDart M (cornerDeleted M d) z))=(face M^3) d := by
    rw [heq]
    rfl
  have hkeep : M.turn (face M (trimDart M (cornerDeleted M d) z))∉cornerDeleted M d := by
    rw [hnext]
    exact corner_deleted_root_retained h hd
  unfold deleteCornerMap
  rw [trimDart_face_skip_one M (cornerDeleted M d) _ _ z hdel hkeep,hnext]

end OMA.A198014Work
