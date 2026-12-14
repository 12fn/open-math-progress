import Morphisms

namespace OMA.S_oeis_a197988

lemma orbit_card_transport {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (f : Fin a ≃ Fin b) (hf : ∀ d, f (p d)=q (f d)) (d : Fin a) :
    (orbit p d).card=(orbit q (f d)).card := by
  have hback (e) : f.symm (q e)=p (f.symm e) := by
    apply f.injective
    rw [f.apply_symm_apply,hf,f.apply_symm_apply]
  have hsc (x y) : p.SameCycle x y ↔ q.SameCycle (f x) (f y) := by
    constructor
    · exact map_perm_sameCycle _ _ _ hf
    · intro h
      simpa using map_perm_sameCycle _ _ _ hback h
  apply Finset.card_nbij f
  · intro e he
    exact (mem_orbit _ _ _).2 ((hsc _ _).1 ((mem_orbit _ _ _).1 he))
  · intro _ _ _ _ h
    exact f.injective h
  · intro e he
    refine ⟨f.symm e,?_,f.apply_symm_apply e⟩
    apply (mem_orbit _ _ _).2
    apply (hsc _ _).2
    simpa using (mem_orbit _ _ _).1 he

lemma orbit_inverse {k : ℕ} (p : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit p.symm d=orbit p d := by
  ext e
  simp only [mem_orbit]
  exact Equiv.Perm.sameCycle_inv

lemma flip_inverse {word : List ℕ} {M : MapData} (hM : IsPatch word M) : M.flip.symm=M.flip := by
  apply Equiv.ext
  intro d
  apply M.flip.injective
  rw [M.flip.apply_symm_apply,(hM.1 d).1]

def pentagonEdgeCount (M : MapData) : ℕ :=
  (Finset.univ.filter (fun d => (orbit (face M) d).card=5 ∧
    (orbit (face M) (M.flip d)).card=5)).card

lemma isomorphic_pentagonEdgeCount {word : List ℕ} {M N : MapData}
    (hN : IsPatch word N) (h : Isomorphic M N) : pentagonEdgeCount M=pentagonEdgeCount N := by
  obtain ⟨e,hf,ht⟩ := h
  have hp : ∀ d, ((orbit (face M) d).card=5 ∧ (orbit (face M) (M.flip d)).card=5) ↔
      ((orbit (face N) (e d)).card=5 ∧ (orbit (face N) (N.flip (e d))).card=5) := by
    rcases ht with ⟨ht,_⟩ | ⟨ht,_⟩
    · have hface (d) : e (face M d)=face N (e d) := by
        simp only [face,Equiv.Perm.mul_apply,ht,hf]
      intro d
      rw [orbit_card_transport (face M) (face N) e hface d,
        orbit_card_transport (face M) (face N) e hface (M.flip d),hf]
    · let k := e.trans N.flip
      have hface (d) : k (face M d)=(face N).symm (k d) := by
        change N.flip (e (M.turn (M.flip d))) = N.flip.symm (N.turn.symm (N.flip (e d)))
        rw [ht,hf,flip_inverse hN]
      have hcard (d) : (orbit (face M) d).card=(orbit (face N) (N.flip (e d))).card := by
        have hh := orbit_card_transport (face M) (face N).symm k hface d
        rw [orbit_inverse] at hh
        exact hh
      intro d
      rw [hcard d,hcard (M.flip d),hf,(hN.1 (e d)).1]
      exact and_comm
  unfold pentagonEdgeCount
  apply Finset.card_nbij e
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hp d).1 (Finset.mem_filter.mp hd).2⟩
  · intro _ _ _ _ he
    exact e.injective he
  · intro d hd
    refine ⟨e.symm d,?_,e.apply_symm_apply d⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(hp _).2 ?_⟩
    simpa using (Finset.mem_filter.mp hd).2

def classPentagonEdgeCount (word : List ℕ) : Classes word → ℕ :=
  Quot.lift (fun P => pentagonEdgeCount P.val)
    (fun _ Q h => isomorphic_pentagonEdgeCount Q.property h)

lemma classPentagonEdgeCount_mk (word : List ℕ) (M : MapData) (hM : IsPatch word M) :
    classPentagonEdgeCount word (Quot.mk _ ⟨M,hM⟩)=pentagonEdgeCount M := rfl

end OMA.S_oeis_a197988
