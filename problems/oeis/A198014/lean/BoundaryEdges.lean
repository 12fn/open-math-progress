import NoChords
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def OnBoundary (M : MapData) (d : Fin M.size) : Prop :=
  ∃ e ∈ outside M, M.turn.SameCycle d e

theorem boundary_vertex_dart {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d e : Fin M.size} (hv : M.turn.SameCycle e d) :
    d=e ∨ d=M.turn.symm e ∨ (degree M e=3 ∧ d=M.turn e) := by
  obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn M.turn e).exists_pow_eq
    (self_mem_orbit _ _) (mem_orbit.mpr hv)
  change i<degree M e at hi
  rcases h.2.2.2.2.2.2.2.2.1 e with h3 | ⟨h2,_⟩
  · rw [h3] at hi
    interval_cases i
    · exact Or.inl hie.symm
    · exact Or.inr (Or.inr ⟨h3,hie.symm⟩)
    · exact Or.inr (Or.inl ((degree_three_inverse h3).trans hie).symm)
  · rw [h2] at hi
    interval_cases i
    · exact Or.inl hie.symm
    · exact Or.inr (Or.inl ((turn_inverse_of_degree_two h2).trans hie).symm)

theorem flip_turn_inverse {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (e : Fin M.size) :
    M.flip (M.turn.symm e)=(face M).symm e := by
  apply (face M).injective
  simp only [Equiv.apply_symm_apply,face,Equiv.Perm.mul_apply,hf]

theorem edge_between_boundary_vertices {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) {d : Fin M.size} (hd : OnBoundary M d) (he : OnBoundary M (M.flip d)) :
    d ∈ outside M ∨ M.flip d ∈ outside M := by
  obtain ⟨e,he,hve⟩ := hd
  rcases boundary_vertex_dart h hve.symm with rfl | hd | ⟨h3,rfl⟩
  · exact Or.inl he
  · right
    rw [hd,flip_turn_inverse (fun d => (h.1 d).1)]
    exact outside_symm_apply he
  · obtain ⟨f,hf,hvf⟩ := he
    exact False.elim (patch_spoke_ends_interior h hn he h3 f hf hvf)

theorem onBoundary_of_outside {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) : OnBoundary M d :=
  ⟨d,hd,Equiv.Perm.SameCycle.refl _ _⟩

theorem onBoundary_sameCycle {M : MapData} {d e : Fin M.size}
    (hd : OnBoundary M d) (he : M.turn.SameCycle d e) : OnBoundary M e := by
  obtain ⟨f,hf,hdf⟩ := hd
  exact ⟨f,hf,he.symm.trans hdf⟩

theorem inside_face_not_outside {M : MapData} {d : Fin M.size}
    (hd : orbit (face M) d ∈ inside M) : d ∉ outside M := by
  intro ho
  have he : orbit (face M) d=outside M := orbit_eq_iff.mpr (mem_orbit.mp ho).symm
  exact (Finset.ne_of_mem_erase hd) he

theorem boundary_face_edge_at_vertex {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : orbit (face M) d ∈ inside M) (hb : OnBoundary M d) :
    M.flip d ∈ outside M ∨ M.flip ((face M).symm d) ∈ outside M := by
  obtain ⟨e,he,hve⟩ := hb
  rcases boundary_vertex_dart h hve.symm with rfl | hd' | ⟨h3,rfl⟩
  · exact False.elim (inside_face_not_outside hd he)
  · left
    rw [hd',flip_turn_inverse (fun d => (h.1 d).1)]
    exact outside_symm_apply he
  · right
    have hh : (face M).symm (M.turn e)=M.flip e := by
      apply (face M).injective
      simp only [Equiv.apply_symm_apply,face,Equiv.Perm.mul_apply,(h.1 e).1]
    rw [hh,(h.1 e).1]
    exact he

end OMA.A198014Work
