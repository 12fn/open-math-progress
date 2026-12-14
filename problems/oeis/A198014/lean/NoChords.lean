import ChordGeometry
import BoundaryPattern
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem patch_no_chord {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hd3 : degree M d=3) (he3 : degree M e=3) :
    M.flip (M.turn d) ≠ M.turn e := by
  obtain ⟨h33,h222,h2⟩ := patch_boundary_pattern h hn
  apply no_chord_of_odd_boundary h h33 h222 _ h2 hd he hd3 he3
  rw [outside_card_boundary h]
  exact ⟨3*n+3,by omega⟩

theorem spoke_endpoint_on_boundary {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M) (hd3 : degree M d=3)
    (hv : M.turn.SameCycle e (M.flip (M.turn d))) :
    degree M e=3 ∧ M.flip (M.turn d)=M.turn e := by
  have hnot0 : M.flip (M.turn d) ≠ e := by
    intro hh
    have hfl : M.flip e=M.turn d := by rw [← hh,(h.1 (M.turn d)).1]
    have hfe : face M e=M.turn (M.turn d) := by simp only [face,Equiv.Perm.mul_apply,hfl]
    have hde : d=face M e := by
      apply outside_vertex_unique h hd (outside_apply he)
      rw [hfe]
      exact ((Equiv.Perm.SameCycle.refl M.turn d).apply_right).apply_right
    have hd2 := degree_two_of_turn_square h (hfe.symm.trans hde.symm)
    omega
  have hnotlast : M.flip (M.turn d) ≠ M.turn.symm e := by
    intro hh
    have hf : face M (M.turn d)=e := by
      change M.turn (M.flip (M.turn d))=e
      rw [hh,M.turn.apply_symm_apply]
    have hdo : M.turn d ∈ outside M := by
      rw [← (face M).symm_apply_apply (M.turn d),hf]
      exact outside_symm_apply he
    exact turn_outside_not_outside h hd hdo
  obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn M.turn e).exists_pow_eq
    (self_mem_orbit _ _) (mem_orbit.mpr hv)
  change i<degree M e at hi
  rcases h.2.2.2.2.2.2.2.2.1 e with he3 | he2
  · rw [he3] at hi
    interval_cases i
    · exact False.elim (hnot0 hie.symm)
    · exact ⟨he3,hie.symm⟩
    · have hh : M.turn.symm e=M.flip (M.turn d) := by
        rw [degree_three_inverse he3]
        exact hie
      exact False.elim (hnotlast hh.symm)
  · rw [he2.1] at hi
    interval_cases i
    · exact False.elim (hnot0 hie.symm)
    · have hh : M.turn.symm e=M.flip (M.turn d) := by
        rw [turn_inverse_of_degree_two he2.1]
        exact hie
      exact False.elim (hnotlast hh.symm)

theorem patch_spoke_ends_interior {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) {d : Fin M.size} (hd : d ∈ outside M) (hd3 : degree M d=3) :
    ∀ e ∈ outside M, ¬ M.turn.SameCycle (M.flip (M.turn d)) e := by
  intro e he hv
  obtain ⟨he3,hch⟩ := spoke_endpoint_on_boundary h hd he hd3 hv.symm
  exact patch_no_chord h hn hd he hd3 he3 hch

end OMA.A198014Work
