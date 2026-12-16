import Morphisms

namespace OMA.S_oeis_a197988

lemma connected_maps_equal {M N : MapData}
    (hc : ∀ d e, Relation.ReflTransGen (adjacent M) d e)
    (f g : Fin M.size → Fin N.size)
    (hft : ∀ d, f (M.turn d)=N.turn (f d))
    (hgt : ∀ d, g (M.turn d)=N.turn (g d))
    (hff : ∀ d, f (M.flip d)=N.flip (f d))
    (hgf : ∀ d, g (M.flip d)=N.flip (g d))
    (d : Fin M.size) (hd : f d=g d) : f=g := by
  funext e
  have hp := hc d e
  induction hp with
  | refl => exact hd
  | @tail a b _ hab ih =>
    rcases hab with hab | hab
    · obtain ⟨k,rfl⟩ := hab.exists_nat_pow_eq
      rw [map_perm_pow _ _ _ hft,map_perm_pow _ _ _ hgt,ih]
    · rw [← hab,hff,hgf,ih]

structure DirectIsomorphism (M N : MapData) where
  equiv : Fin M.size ≃ Fin N.size
  flip_eq : ∀ d, equiv (M.flip d)=N.flip (equiv d)
  turn_eq : ∀ d, equiv (M.turn d)=N.turn (equiv d)

lemma directIsomorphism_ext {word : List ℕ} {M N : MapData} (hM : IsPatch word M)
    (f g : DirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g := by
  have he : (f.equiv : Fin M.size → Fin N.size)=g.equiv :=
    connected_maps_equal hM.2.2.2.1 _ _ f.turn_eq g.turn_eq f.flip_eq g.flip_eq d hd
  cases f
  cases g
  have hh := Equiv.ext (congrFun he)
  cases hh
  rfl

lemma finite_directIsomorphisms {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (DirectIsomorphism M N) := by
  apply Finite.of_injective (fun f : DirectIsomorphism M N => f.equiv M.root)
  intro f g h
  exact directIsomorphism_ext hM f g M.root h

lemma directIsomorphism_count_le {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Nat.card (DirectIsomorphism M N) ≤ N.size := by
  simpa using Nat.card_le_card_of_injective (fun f : DirectIsomorphism M N => f.equiv M.root)
    (fun _ _ h => directIsomorphism_ext hM _ _ M.root h)

lemma directIsomorphism_preserves_face {M N : MapData} (f : DirectIsomorphism M N)
    (d : Fin M.size) : f.equiv (face M d)=face N (f.equiv d) := by
  simp only [face,Equiv.Perm.mul_apply,f.turn_eq,f.flip_eq]

lemma directIsomorphism_preserves_degree {M N : MapData} (f : DirectIsomorphism M N)
    (d : Fin M.size) : degree M d=degree N (f.equiv d) := by
  have hback (e) : f.equiv.symm (N.turn e)=M.turn (f.equiv.symm e) := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,f.turn_eq,f.equiv.apply_symm_apply]
  have hsc (a b) : M.turn.SameCycle a b ↔ N.turn.SameCycle (f.equiv a) (f.equiv b) := by
    constructor
    · exact map_perm_sameCycle _ _ _ f.turn_eq
    · intro h
      simpa using map_perm_sameCycle _ _ _ hback h
  unfold degree
  apply Finset.card_nbij f.equiv
  · intro e he
    exact (mem_orbit _ _ _).2 ((hsc _ _).1 ((mem_orbit _ _ _).1 he))
  · intro _ _ _ _ h
    exact f.equiv.injective h
  · intro e he
    refine ⟨f.equiv.symm e,?_,f.equiv.apply_symm_apply e⟩
    apply (mem_orbit _ _ _).2
    apply (hsc _ _).2
    simpa using (mem_orbit _ _ _).1 he

end OMA.S_oeis_a197988
