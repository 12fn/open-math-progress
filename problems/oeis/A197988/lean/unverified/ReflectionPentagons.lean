import ReflectionSquare

namespace OMA.S_oeis_a197988

lemma involutive_card_three_fixed {A : Type*} [Fintype A] (hc : Fintype.card A=3)
    (p : Equiv.Perm A) (hi : Function.Involutive p) : ∃ a, p a=a := by
  by_contra! hf
  have h3 := fixedPointFree_perm_card_three hc p hf
  have h2 : p^2=1 := by ext a; exact hi a
  have he : p=1 := by
    calc
      p = p^3 := by rw [show (3:ℕ)=2+1 by rfl,pow_succ,h2,one_mul]
      _ = 1 := h3
  have hpos : 0<Fintype.card A := by omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  exact hf a (by rw [he]; rfl)

namespace RimReverseIsomorphism
variable {M : MapData} {word : List ℕ} (f : RimReverseIsomorphism M M) (hM : IsPatch word M)

def onFaces : Equiv.Perm (Fin M.size) := f.equiv.trans M.flip

include hM

lemma onFaces_involutive : Function.Involutive f.onFaces := by
  intro d
  change M.flip (f.equiv (M.flip (f.equiv d)))=d
  rw [f.flip_eq,(hM.1 _).1,rim_reverse_square hM]

lemma onFaces_image_orbit (d : Fin M.size) :
    (orbit (face M) d).image f.onFaces=orbit (face M) (f.onFaces d) := by
  ext e
  simp only [Finset.mem_image,mem_orbit]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact Equiv.Perm.sameCycle_inv.mp (map_perm_sameCycle (face M) (face M).symm
      f.onFaces (f.conjugates_face hM) ha)
  · intro he
    refine ⟨f.onFaces e,?_,f.onFaces_involutive hM e⟩
    have hh := Equiv.Perm.sameCycle_inv.mp (map_perm_sameCycle (face M) (face M).symm
      f.onFaces (f.conjugates_face hM) he)
    change (face M).SameCycle (f.onFaces (f.onFaces d)) (f.onFaces e) at hh
    rw [f.onFaces_involutive hM] at hh
    exact hh

lemma onFaces_maps_inside {F : Finset (Fin M.size)} (hF : F ∈ inside M) :
    F.image f.onFaces ∈ inside M := by
  obtain ⟨hne,hF⟩ := Finset.mem_erase.mp hF
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hF
  rw [f.onFaces_image_orbit hM]
  apply Finset.mem_erase.mpr
  refine ⟨?_,orbit_mem_orbits _ _⟩
  intro he
  have hd : f.onFaces d ∈ outside M := he ▸ mem_own_orbit _ _
  have hh := f.maps_outside hM hd
  change f.onFaces (f.onFaces d) ∈ outside M at hh
  rw [f.onFaces_involutive hM] at hh
  exact hne (orbit_eq_of_mem (face M) M.root d hh)

end RimReverseIsomorphism

lemma reflection_fixed_pentagon {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) :
    ∃ F ∈ inside M, F.card=5 ∧ F.image f.onFaces=F := by
  classical
  let S := (inside M).filter (fun F => F.card=5)
  let A := {F // F ∈ S}
  let g : A → A := fun F => ⟨F.val.image f.onFaces,Finset.mem_filter.mpr
    ⟨f.onFaces_maps_inside hM (Finset.mem_filter.mp F.property).1,
      (Finset.card_image_of_injective F.val f.onFaces.injective).trans (Finset.mem_filter.mp F.property).2⟩⟩
  have hg : Function.Involutive g := by
    intro F
    apply Subtype.ext
    change (F.val.image f.onFaces).image f.onFaces=F.val
    rw [Finset.image_image]
    have he : (f.onFaces ∘ f.onFaces)=id := funext (f.onFaces_involutive hM)
    rw [he]
    exact Finset.image_id
  let p : Equiv.Perm A := Equiv.ofBijective g hg.bijective
  have hc : Fintype.card A=3 := by
    change Fintype.card S=3
    rw [Fintype.card_coe]
    exact hM.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨F,hF⟩ := involutive_card_three_fixed hc p hg
  exact ⟨F.val,(Finset.mem_filter.mp F.property).1,(Finset.mem_filter.mp F.property).2,
    congrArg Subtype.val hF⟩

end OMA.S_oeis_a197988
