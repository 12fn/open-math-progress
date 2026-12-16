import RimSymmetry
import PentagonInvariant

namespace OMA.S_oeis_a197988

structure RimReverseIsomorphism (M N : MapData) where
  equiv : Fin M.size ≃ Fin N.size
  flip_eq : ∀ d, equiv (M.flip d)=N.flip (equiv d)
  turn_eq : ∀ d, equiv (M.turn d)=N.turn.symm (equiv d)
  root_cycle : (face N).SameCycle (N.flip (equiv M.root)) N.root

namespace RimReverseIsomorphism
variable {M N : MapData} (f : RimReverseIsomorphism M N)

lemma preserves_degree (d : Fin M.size) : degree M d=degree N (f.equiv d) := by
  have hh := orbit_card_transport M.turn N.turn.symm f.equiv f.turn_eq d
  rw [orbit_inverse] at hh
  exact hh

lemma conjugates_face {word : List ℕ} (hN : IsPatch word N) (d : Fin M.size) :
    N.flip (f.equiv (face M d))=(face N).symm (N.flip (f.equiv d)) := by
  change N.flip (f.equiv (M.turn (M.flip d)))=N.flip.symm (N.turn.symm (N.flip (f.equiv d)))
  rw [f.turn_eq,f.flip_eq,flip_inverse hN]

lemma maps_outside {word : List ℕ} (hN : IsPatch word N)
    {d : Fin M.size} (hd : d ∈ outside M) : N.flip (f.equiv d) ∈ outside N := by
  have hh := map_perm_sameCycle (face M) (face N).symm (fun d => N.flip (f.equiv d))
    (f.conjugates_face hN) ((mem_orbit _ _ _).1 hd)
  have hh' : (face N).SameCycle (N.flip (f.equiv M.root)) (N.flip (f.equiv d)) :=
    Equiv.Perm.sameCycle_inv.mp hh
  exact (mem_orbit _ _ _).2 (f.root_cycle.symm.trans hh')

lemma maps_breaks {word : List ℕ} (hN : IsPatch word N)
    {d : Fin M.size} (hd : d ∈ breaks M) : N.flip (f.equiv d) ∈ breaks N := by
  obtain ⟨ho,h2,hnext⟩ := Finset.mem_filter.mp hd
  apply Finset.mem_filter.mpr
  refine ⟨f.maps_outside hN ho,?_,?_⟩
  · have hh := f.preserves_degree (face M d)
    have he : f.equiv (face M d)=N.turn.symm (N.flip (f.equiv d)) := by
      simp only [face,Equiv.Perm.mul_apply,f.turn_eq,f.flip_eq]
    rw [he] at hh
    have hdg := degree_sameCycle ((Equiv.Perm.SameCycle.refl N.turn (N.flip (f.equiv d))).symm_apply_right)
    omega
  · have he : face N (N.flip (f.equiv d))=N.turn (f.equiv d) := by
      simp only [face,Equiv.Perm.mul_apply,(hN.1 (f.equiv d)).1]
    rw [he]
    have hdg := degree_sameCycle ((Equiv.Perm.SameCycle.refl N.turn (f.equiv d)).apply_right)
    have hh := f.preserves_degree d
    omega

lemma ext {word : List ℕ} (hM : IsPatch word M)
    (g : RimReverseIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g := by
  let K : MapData := ⟨N.size,N.flip,N.turn.symm,N.root⟩
  have he := connected_maps_equal (N:=K) hM.2.2.2.1 f.equiv g.equiv
    f.turn_eq g.turn_eq f.flip_eq g.flip_eq d hd
  have hh : f.equiv=g.equiv := Equiv.ext (congrFun he)
  cases f
  cases g
  cases hh
  rfl

end RimReverseIsomorphism

lemma rim_reverse_count_le_three {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimReverseIsomorphism M N) ≤ 3 := by
  have hcM := card_breaks hn hM
  have hcN := card_breaks hn hN
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(breaks M).card by omega)
  let f : RimReverseIsomorphism M N → {e // e ∈ breaks N} :=
    fun g => ⟨N.flip (g.equiv d),g.maps_breaks hN hd⟩
  have hi : Function.Injective f := by
    intro g h he
    exact g.ext hM h d (N.flip.injective (congrArg Subtype.val he))
  have hh := Nat.card_le_card_of_injective f hi
  simpa [Nat.card_eq_fintype_card,hcN] using hh

lemma finite_rim_direct {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (RimDirectIsomorphism M N) := by
  apply Finite.of_injective (fun f : RimDirectIsomorphism M N => f.equiv M.root)
  intro f g h
  exact f.ext hM g M.root h

lemma finite_rim_reverse {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (RimReverseIsomorphism M N) := by
  apply Finite.of_injective (fun f : RimReverseIsomorphism M N => f.equiv M.root)
  intro f g h
  exact f.ext hM g M.root h

lemma signed_isomorphism_count_le_six {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimDirectIsomorphism M N ⊕ RimReverseIsomorphism M N) ≤ 6 := by
  let := finite_rim_direct hM (N:=N)
  let := finite_rim_reverse hM (N:=N)
  rw [Nat.card_sum]
  have hd := rim_direct_count_le_three hn hM hN
  have hr := rim_reverse_count_le_three hn hM hN
  omega

lemma isomorphic_iff_signed {M N : MapData} :
    Isomorphic M N ↔ Nonempty (RimDirectIsomorphism M N ⊕ RimReverseIsomorphism M N) := by
  constructor
  · rintro ⟨e,hf,⟨ht,hr⟩|⟨ht,hr⟩⟩
    · exact ⟨Sum.inl ⟨⟨e,hf,ht⟩,hr⟩⟩
    · exact ⟨Sum.inr ⟨e,hf,ht,hr⟩⟩
  · rintro ⟨f|f⟩
    · exact ⟨f.equiv,f.flip_eq,Or.inl ⟨f.turn_eq,f.root_cycle⟩⟩
    · exact ⟨f.equiv,f.flip_eq,Or.inr ⟨f.turn_eq,f.root_cycle⟩⟩

end OMA.S_oeis_a197988
