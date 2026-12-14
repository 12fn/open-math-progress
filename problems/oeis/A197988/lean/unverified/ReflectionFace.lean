import ReflectionAxis

namespace OMA.S_oeis_a197988

lemma involutive_odd_fixed {A : Type*} [Fintype A] (p : Equiv.Perm A)
    (hi : Function.Involutive p) (hc : Odd (Fintype.card A)) : ∃ a, p a=a := by
  classical
  by_contra! hf
  have h2 : p^2=1 := by ext a; exact hi a
  have hs : p.support=Finset.univ := by ext a; simp [hf a]
  have hh := Equiv.Perm.two_dvd_card_support h2
  rw [hs,Finset.card_univ] at hh
  exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr hh)

lemma reversing_odd_cycle_fixed_unique {A : Type*} [Fintype A] [DecidableEq A]
    (p q : Equiv.Perm A) (S : Finset A)
    (hp : p.IsCycleOn (S:Set A)) (hq : Function.Involutive q)
    (hcomm : ∀ a, q (p a)=p.symm (q a))
    (hmap : ∀ a ∈ S, q a ∈ S) (hodd : Odd S.card) :
    ∃! a : {a // a ∈ S}, q a.val=a.val := by
  classical
  let f : {a // a ∈ S} → {a // a ∈ S} := fun a => ⟨q a.val,hmap a.val a.property⟩
  have hf : Function.Involutive f := by intro a; apply Subtype.ext; exact hq a.val
  let r := Equiv.ofBijective f hf.bijective
  have hr : Odd (Fintype.card {a // a ∈ S}) := by simpa using hodd
  obtain ⟨a,ha⟩ := involutive_odd_fixed r hf hr
  have hqa : q a.val=a.val := congrArg Subtype.val ha
  refine ⟨a,hqa,?_⟩
  intro b hb
  obtain ⟨j,hj,hjb⟩ := hp.exists_pow_eq a.property b.property
  have hh : (p^j) a.val=(p.symm^j) a.val := by
    calc
      (p^j) a.val = b.val := hjb
      _ = q b.val := hb.symm
      _ = q ((p^j) a.val) := congrArg q hjb.symm
      _ = (p.symm^j) (q a.val) := map_perm_pow _ _ _ hcomm _ _
      _ = (p.symm^j) a.val := by rw [hqa]
  have h2 : (p^(2*j)) a.val=a.val := by
    have he := congrArg (fun d => (p^j) d) hh
    change (p^j) ((p^j) a.val)=(p^j) ((p⁻¹^j) a.val) at he
    rw [← Equiv.Perm.mul_apply,← pow_add,← Equiv.Perm.mul_apply,inv_pow,mul_inv_cancel] at he
    simpa only [two_mul,Equiv.Perm.one_apply] using he
  have hdiv := (hp.pow_apply_eq a.property).1 h2
  have hc : S.card.Coprime 2 := Nat.coprime_two_right.mpr hodd
  have hd : S.card ∣ j := hc.dvd_of_dvd_mul_left hdiv
  have hz : j=0 := Nat.eq_zero_of_dvd_of_lt hd hj
  apply Subtype.ext
  simpa [hz] using hjb.symm

lemma reflection_pentagon_unique_axis_dart {word : List ℕ} {M : MapData}
    (hM : IsPatch word M) (f : RimReverseIsomorphism M M)
    {F : Finset (Fin M.size)} (hF : F ∈ inside M) (h5 : F.card=5)
    (hfix : F.image f.onFaces=F) :
    ∃! d : {d // d ∈ F}, f.onFaces d.val=d.val := by
  have hm (d) (hd : d ∈ F) : f.onFaces d ∈ F := by
    rw [← hfix]
    exact Finset.mem_image.mpr ⟨d,hd,rfl⟩
  have ho : F ∈ orbits (face M) := (Finset.mem_erase.mp hF).2
  obtain ⟨d,_,he⟩ := Finset.mem_image.mp ho
  have hp : (face M).IsCycleOn (F : Set (Fin M.size)) :=
    he ▸ BoundaryAudit.isCycleOn_orbit (face M) d
  exact reversing_odd_cycle_fixed_unique (face M) f.onFaces F hp
    (f.onFaces_involutive hM) (f.conjugates_face hM) hm (by rw [h5]; decide)

end OMA.S_oeis_a197988
