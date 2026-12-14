import CornerBoundary
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem deleteCornerMap_outside_cases {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5)
    {e : Fin (deleteCornerMap h hd).size} (he : e∈outside (deleteCornerMap h hd)) :
    trimDart M (cornerDeleted M d) e∈outside M ∨
      trimDart M (cornerDeleted M d) e=M.turn d ∨
      trimDart M (cornerDeleted M d) e=M.flip (M.turn ((face M^3) d)) := by
  let N := deleteCornerMap h hd
  obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn (face N) N.root).exists_pow_eq (self_mem_orbit _ _) he
  change i<(outside N).card at hi
  rw [deleteCornerMap_pentagonal_outside_card h hn hd h0 h1 h2 h3 h5] at hi
  by_cases hi0 : i≤6*n+3
  · left
    rw [← hie,deleteCornerMap_outer_walk h hd i hi0]
    exact mem_orbit.mpr (mem_orbit.mp hd).pow_right
  · have hc : i=6*n+4 ∨ i=6*n+5 := by omega
    obtain ⟨hS,hA,_⟩ := deleteCornerMap_pentagonal_walk h hn hd h0 h1 h2 h3 h5
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inl (by rw [← hie]; exact hS))
    · exact Or.inr (Or.inr (by rw [← hie]; exact hA))

theorem deleteCornerMap_outside_vertex_unique {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5)
    {e f : Fin (deleteCornerMap h hd).size}
    (he : e∈outside (deleteCornerMap h hd)) (hf : f∈outside (deleteCornerMap h hd))
    (hv : (deleteCornerMap h hd).turn.SameCycle e f) : e=f := by
  let embed := trimDart M (cornerDeleted M d)
  let s := M.turn d
  let a := M.flip (M.turn ((face M^3) d))
  have hdel : d∈cornerDeleted M d := by simp [cornerDeleted,cornerBoundaryEdges]
  have hds : M.turn.SameCycle d s := (Equiv.Perm.SameCycle.refl M.turn d).apply_right
  have hA : ∀ x∈outside M, ¬M.turn.SameCycle a x :=
    patch_spoke_ends_interior h hn (mem_orbit.mpr (mem_orbit.mp hd).pow_right) h3
  have hS : ∀ z : Fin (deleteCornerMap h hd).size, embed z∈outside M → ¬M.turn.SameCycle s (embed z) := by
    intro z hz hsz
    have heq : d=embed z := outside_vertex_unique h hd hz (hds.trans hsz)
    exact trimDart_retained M (cornerDeleted M d) z
      ((congrArg (fun x => x∈cornerDeleted M d) heq).mp hdel)
  have hsa : ¬M.turn.SameCycle s a := by
    intro hsa
    exact hA d hd (hds.trans hsa).symm
  have hv' : M.turn.SameCycle (embed e) (embed f) :=
    (trimDart_turn_cycle M (cornerDeleted M d) (corner_deleted_flip (fun x => (h.1 x).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩ e f).mp hv
  apply trimDart_injective M (cornerDeleted M d)
  change embed e=embed f
  have hec := deleteCornerMap_outside_cases h hn hd h0 h1 h2 h3 h5 he
  have hfc := deleteCornerMap_outside_cases h hn hd h0 h1 h2 h3 h5 hf
  change embed e∈outside M ∨ embed e=s ∨ embed e=a at hec
  change embed f∈outside M ∨ embed f=s ∨ embed f=a at hfc
  rcases hec with hec | hec | hec <;> rcases hfc with hfc | hfc | hfc
  · exact outside_vertex_unique h hec hfc hv'
  · exact False.elim (hS e hec (hfc ▸ hv'.symm))
  · exact False.elim (hA (embed e) hec (hfc ▸ hv'.symm))
  · exact False.elim (hS f hfc (hec ▸ hv'))
  · exact hec.trans hfc.symm
  · exact False.elim (hsa (hec ▸ hfc ▸ hv'))
  · exact False.elim (hA (embed f) hfc (hec ▸ hv'))
  · exact False.elim (hsa (hfc ▸ hec ▸ hv'.symm))
  · exact hec.trans hfc.symm

end OMA.A198014Work
