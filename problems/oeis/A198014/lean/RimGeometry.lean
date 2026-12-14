import BoundaryEdges
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def RimEdge (M : MapData) (d : Fin M.size) : Prop := M.flip d ∈ outside M

instance (M : MapData) (d : Fin M.size) : Decidable (RimEdge M d) := inferInstanceAs (Decidable (_ ∈ outside M))

theorem rim_onBoundary {M : MapData} {w : List ℕ} (h : IsPatch w M) {d : Fin M.size}
    (hd : RimEdge M d) : OnBoundary M d := by
  refine ⟨face M (M.flip d),outside_apply hd,?_⟩
  have hh : face M (M.flip d)=M.turn d := by simp only [face,Equiv.Perm.mul_apply,(h.1 d).1]
  rw [hh]
  exact (Equiv.Perm.SameCycle.refl M.turn d).apply_right

theorem rim_no_single_gap {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    {d : Fin M.size} (hi : orbit (face M) d ∈ inside M)
    (hp : RimEdge M ((face M).symm d)) (hs : RimEdge M (face M d)) : RimEdge M d := by
  have hd : OnBoundary M d := by
    have hh := onBoundary_of_outside hp
    have hv := onBoundary_sameCycle hh (Equiv.Perm.SameCycle.refl M.turn (M.flip ((face M).symm d))).apply_right
    have heq : M.turn (M.flip ((face M).symm d))=d := (face M).apply_symm_apply d
    rwa [heq] at hv
  have hfd : OnBoundary M (M.flip d) := by
    have hv : M.turn.SameCycle (face M d) (M.flip d) :=
      (Equiv.Perm.SameCycle.refl M.turn (M.flip d)).apply_left
    exact onBoundary_sameCycle (rim_onBoundary h hs) hv
  rcases edge_between_boundary_vertices h hn hd hfd with ho | ho
  · exact False.elim (inside_face_not_outside hi ho)
  · exact ho

theorem rim_no_single_edge {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    {d : Fin M.size} (hd : RimEdge M d) :
    RimEdge M ((face M).symm d) ∨ RimEdge M (face M d) := by
  obtain ⟨h33,_,_⟩ := patch_boundary_pattern h hn
  have hf (a : Fin M.size) := (h.1 a).1
  have he : M.flip d ∈ outside M := hd
  have h2 : degree M (M.flip d)=2 ∨ degree M (face M (M.flip d))=2 := by
    have hA := h.2.2.2.2.2.2.2.2.1 (M.flip d)
    have hB := h.2.2.2.2.2.2.2.2.1 (face M (M.flip d))
    have hh := h33 (M.flip d) he
    omega
  rcases h2 with h2 | h2
  · right
    change M.flip (face M d) ∈ outside M
    have heq : face M d=M.turn (M.flip d) := rfl
    rw [heq,← turn_inverse_of_degree_two h2,flip_turn_inverse hf]
    exact outside_symm_apply he
  · left
    have hh := inner_face_step_at_degree_two hf h2
    have heq : (face M).symm d=M.flip (face M (M.flip d)) := by
      apply (face M).injective
      rw [(face M).apply_symm_apply]
      simpa only [Equiv.symm_apply_apply,hf] using hh.symm
    change M.flip ((face M).symm d) ∈ outside M
    rw [heq,hf]
    exact outside_apply he

theorem consecutive_rim_edges {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : RimEdge M d) (he : RimEdge M (face M d)) :
    degree M (M.flip d)=2 ∧ face M (M.flip (face M d))=M.flip d := by
  have hh : face M (M.flip (face M d))=M.turn (M.turn (M.flip d)) := by
    simp only [face,Equiv.Perm.mul_apply,fun a => (h.1 a).1]
  have hv : M.flip d=face M (M.flip (face M d)) := by
    apply outside_vertex_unique h hd (outside_apply he)
    rw [hh]
    exact ((Equiv.Perm.SameCycle.refl M.turn (M.flip d)).apply_right).apply_right
  exact ⟨degree_two_of_turn_square h (hh.symm.trans hv.symm),hv.symm⟩

theorem rim_no_four {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    (d : Fin M.size) (h0 : RimEdge M d) (h1 : RimEdge M (face M d))
    (h2 : RimEdge M (face M (face M d))) : ¬ RimEdge M (face M (face M (face M d))) := by
  intro h3
  obtain ⟨a,ha⟩ := consecutive_rim_edges h h0 h1
  obtain ⟨b,hb⟩ := consecutive_rim_edges h h1 h2
  obtain ⟨c,hc⟩ := consecutive_rim_edges h h2 h3
  obtain ⟨_,h222,_⟩ := patch_boundary_pattern h hn
  have hh := h222 (M.flip (face M (face M d))) h2 c
  rw [hb,ha] at hh
  exact hh b a

end OMA.A198014Work
