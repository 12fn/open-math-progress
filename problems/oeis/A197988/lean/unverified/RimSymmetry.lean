import BreakEdges

namespace OMA.S_oeis_a197988

structure RimDirectIsomorphism (M N : MapData) extends DirectIsomorphism M N where
  root_cycle : (face N).SameCycle (equiv M.root) N.root

namespace RimDirectIsomorphism

variable {M N : MapData} (f : RimDirectIsomorphism M N)

lemma maps_outside {d : Fin M.size} (hd : d ∈ outside M) : f.equiv d ∈ outside N := by
  apply (mem_orbit _ _ _).2
  exact f.root_cycle.symm.trans (map_perm_sameCycle (face M) (face N) f.equiv
    (directIsomorphism_preserves_face f.toDirectIsomorphism) ((mem_orbit _ _ _).1 hd))

lemma maps_breaks {d : Fin M.size} (hd : d ∈ breaks M) : f.equiv d ∈ breaks N := by
  obtain ⟨ho,h2,hnext⟩ := Finset.mem_filter.mp hd
  apply Finset.mem_filter.mpr
  refine ⟨f.maps_outside ho,?_,?_⟩
  · exact (directIsomorphism_preserves_degree f.toDirectIsomorphism d).symm.trans h2
  · rw [← directIsomorphism_preserves_face f.toDirectIsomorphism d]
    exact (directIsomorphism_preserves_degree f.toDirectIsomorphism (face M d)).symm.trans hnext

lemma ext {word : List ℕ} (hM : IsPatch word M)
    (g : RimDirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g := by
  have hh := directIsomorphism_ext hM f.toDirectIsomorphism g.toDirectIsomorphism d hd
  cases f
  cases g
  cases hh
  rfl

def symm : RimDirectIsomorphism N M where
  equiv := f.equiv.symm
  flip_eq d := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,f.flip_eq,f.equiv.apply_symm_apply]
  turn_eq d := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,f.turn_eq,f.equiv.apply_symm_apply]
  root_cycle := by
    have hface (d) : f.equiv.symm (face N d)=face M (f.equiv.symm d) := by
      apply f.equiv.injective
      rw [f.equiv.apply_symm_apply,directIsomorphism_preserves_face f.toDirectIsomorphism,
        f.equiv.apply_symm_apply]
    have hh := map_perm_sameCycle (face N) (face M) f.equiv.symm hface f.root_cycle
    simpa using hh.symm

lemma mem_outside_iff (d : Fin M.size) : f.equiv d ∈ outside N ↔ d ∈ outside M := by
  constructor
  · intro hd
    simpa [symm] using f.symm.maps_outside hd
  · exact f.maps_outside

lemma image_orbit (d : Fin M.size) : (orbit (face M) d).image f.equiv=orbit (face N) (f.equiv d) := by
  ext e
  simp only [Finset.mem_image,mem_orbit]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face f.toDirectIsomorphism) ha
  · intro he
    refine ⟨f.equiv.symm e,?_,f.equiv.apply_symm_apply e⟩
    have hh := map_perm_sameCycle _ _ _
      (directIsomorphism_preserves_face f.symm.toDirectIsomorphism) he
    simpa [symm] using hh

lemma maps_inside {F : Finset (Fin M.size)} (hF : F ∈ inside M) : F.image f.equiv ∈ inside N := by
  obtain ⟨hne,hF⟩ := Finset.mem_erase.mp hF
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hF
  rw [f.image_orbit]
  apply Finset.mem_erase.mpr
  refine ⟨?_,orbit_mem_orbits _ _⟩
  intro he
  have hd : f.equiv d ∈ outside N := he ▸ mem_own_orbit (face N) (f.equiv d)
  have hdm := (f.mem_outside_iff d).1 hd
  exact hne (orbit_eq_of_mem (face M) M.root d hdm)

end RimDirectIsomorphism

lemma rim_direct_count_le_three {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimDirectIsomorphism M N) ≤ 3 := by
  have hcM := card_breaks hn hM
  have hcN := card_breaks hn hN
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(breaks M).card by omega)
  let f : RimDirectIsomorphism M N → {e // e ∈ breaks N} :=
    fun g => ⟨g.equiv d,g.maps_breaks hd⟩
  have hi : Function.Injective f := by
    intro g h he
    exact g.ext hM h d (congrArg Subtype.val he)
  have hh := Nat.card_le_card_of_injective f hi
  simpa [Nat.card_eq_fintype_card,hcN] using hh

lemma fixedPointFree_perm_three (p : Equiv.Perm (Fin 3))
    (h : ∀ a, p a≠a) : p^3=1 := by
  have hc : ∀ q : Equiv.Perm (Fin 3), (∀ a, q a≠a) → q^3=1 := by decide
  exact hc p h

lemma fixedPointFree_perm_card_three {A : Type*} [Fintype A]
    (hc : Fintype.card A=3) (p : Equiv.Perm A) (h : ∀ a, p a≠a) : p^3=1 := by
  let e : A ≃ Fin 3 := (Fintype.equivFin A).trans (finCongr hc)
  let q : Equiv.Perm (Fin 3) := e.symm.trans (p.trans e)
  have hq : ∀ a, q a≠a := by
    intro a ha
    have hh := congrArg e.symm ha
    apply h (e.symm a)
    simpa [q] using hh
  have h3 := fixedPointFree_perm_three q hq
  apply Equiv.ext
  intro a
  have hh := congrArg (fun r : Equiv.Perm (Fin 3) => r (e a)) h3
  apply e.injective
  simpa [q,pow_succ,Equiv.Perm.mul_apply] using hh

lemma rim_direct_cube {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) : f.equiv^3=1 := by
  classical
  by_cases hf : f.equiv=1
  · simp [hf]
  have hfree : ∀ d, f.equiv d≠d := by
    intro d hd
    apply hf
    apply Equiv.ext
    exact congrFun (connected_maps_equal hM.2.2.2.1 f.equiv id f.turn_eq
      (fun _ => rfl) f.flip_eq (fun _ => rfl) d hd)
  let A := {d // d ∈ breaks M}
  let g : A → A := fun d => ⟨f.equiv d.val,f.maps_breaks d.property⟩
  have hg : Function.Bijective g := by
    apply Function.Injective.bijective_of_finite
    intro a b h
    apply Subtype.ext
    exact f.equiv.injective (congrArg Subtype.val h)
  let p : Equiv.Perm A := Equiv.ofBijective g hg
  have hp : ∀ a, p a≠a := by
    intro a ha
    exact hfree a.val (congrArg Subtype.val ha)
  have hcard : Fintype.card A=3 := by simpa [A] using card_breaks hn hM
  have hp3 := fixedPointFree_perm_card_three hcard p hp
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(breaks M).card by rw [card_breaks hn hM]; decide)
  have hfixed : (f.equiv^3) d=d := by
    have hh := congrArg (fun r : Equiv.Perm A => (r ⟨d,hd⟩).val) hp3
    simpa [p,g,pow_succ,Equiv.Perm.mul_apply] using hh
  have hturn (d) : (f.equiv^3) (M.turn d)=M.turn ((f.equiv^3) d) := by
    simp [pow_succ,Equiv.Perm.mul_apply,f.turn_eq]
  have hflip (d) : (f.equiv^3) (M.flip d)=M.flip ((f.equiv^3) d) := by
    simp [pow_succ,Equiv.Perm.mul_apply,f.flip_eq]
  apply Equiv.ext
  exact congrFun (connected_maps_equal hM.2.2.2.1 (fun x => (f.equiv^3) x) id hturn
    (fun _ => rfl) hflip (fun _ => rfl) d hfixed)

lemma rim_direct_no_fixed_dart {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimDirectIsomorphism M M) (hf : f.equiv≠1) (d : Fin M.size) : f.equiv d≠d := by
  intro hd
  apply hf
  apply Equiv.ext
  exact congrFun (connected_maps_equal hM.2.2.2.1 f.equiv id f.turn_eq
    (fun _ => rfl) f.flip_eq (fun _ => rfl) d hd)

lemma rim_direct_moves_pentagon {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1)
    (F : Finset (Fin M.size)) (hF : F.card=5) : F.image f.equiv≠F := by
  classical
  intro hfixed
  let A := {d // d ∈ F}
  let g : A → A := fun d => ⟨f.equiv d.val, Eq.mp (congrArg (fun S : Finset (Fin M.size) => f.equiv d.val ∈ S) hfixed) (Finset.mem_image.mpr ⟨d.val,d.property,rfl⟩)⟩
  have hg : Function.Bijective g := by
    apply Function.Injective.bijective_of_finite
    intro a b h
    apply Subtype.ext
    exact f.equiv.injective (congrArg Subtype.val h)
  let p : Equiv.Perm A := Equiv.ofBijective g hg
  have hc : Fintype.card A=5 := by simpa [A] using hF
  have hp3 : p^3=1 := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    have hh := congrArg (fun e : Equiv.Perm (Fin M.size) => e a.val) (rim_direct_cube hn hM f)
    simpa [p,g,pow_succ,Equiv.Perm.mul_apply] using hh
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a,ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p:=3) (n:=1)
    (show ¬3∣Fintype.card A by rw [hc]; decide) (by simpa using hp3)
  exact rim_direct_no_fixed_dart hM f hf a.val (congrArg Subtype.val ha)

end OMA.S_oeis_a197988
