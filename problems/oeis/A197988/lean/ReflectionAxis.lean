import ReflectionPentagons

namespace OMA.S_oeis_a197988

lemma reversing_boundary_fixed_unique {n : ℕ} {M : MapData}
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M)
    {a b : Fin M.size} (ha : a ∈ outside M) (hb : b ∈ outside M)
    (hfa : f.onFaces a=a) (hfb : f.onFaces b=b) : a=b := by
  have hc := BoundaryAudit.isCycleOn_orbit (face M) M.root
  obtain ⟨j,hj,hjb⟩ := hc.exists_pow_eq ha hb
  have hh : (face M^j) a=((face M).symm^j) a := by
    calc
      (face M^j) a = b := hjb
      _ = f.onFaces b := hfb.symm
      _ = f.onFaces ((face M^j) a) := congrArg f.onFaces hjb.symm
      _ = ((face M).symm^j) (f.onFaces a) :=
        map_perm_pow _ _ _ (f.conjugates_face hM) _ _
      _ = ((face M).symm^j) a := by rw [hfa]
  have h2 : (face M^(2*j)) a=a := by
    have he := congrArg (fun d => (face M^j) d) hh
    change (face M^j) ((face M^j) a)=(face M^j) (((face M)⁻¹^j) a) at he
    rw [← Equiv.Perm.mul_apply,← pow_add,← Equiv.Perm.mul_apply,inv_pow,mul_inv_cancel] at he
    simpa only [two_mul,Equiv.Perm.one_apply] using he
  have hdiv := (hc.pow_apply_eq ha).1 h2
  change (outside M).card ∣ 2*j at hdiv
  change j < (outside M).card at hj
  rw [outside_card hM] at hdiv hj
  have hcop : (6*n+3).Coprime 2 := Nat.coprime_two_right.mpr ⟨3*n+1,by omega⟩
  have hd : 6*n+3 ∣ j := hcop.dvd_of_dvd_mul_left hdiv
  have hz : j=0 := Nat.eq_zero_of_dvd_of_lt hd hj
  simpa [hz] using hjb

lemma reflection_unique_axis {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M) :
    ∃! d : {d // d ∈ breaks M}, f.onFaces d.val=d.val := by
  classical
  let A := {d // d ∈ breaks M}
  let g : A → A := fun d => ⟨f.onFaces d.val,f.maps_breaks hM d.property⟩
  have hg : Function.Involutive g := by
    intro d
    apply Subtype.ext
    exact f.onFaces_involutive hM d.val
  let p : Equiv.Perm A := Equiv.ofBijective g hg.bijective
  have hc : Fintype.card A=3 := by simpa [A] using card_breaks hn hM
  obtain ⟨d,hd⟩ := involutive_card_three_fixed hc p hg
  refine ⟨d,congrArg Subtype.val hd,?_⟩
  intro e he
  apply Subtype.ext
  exact reversing_boundary_fixed_unique hM f (Finset.mem_filter.mp e.property).1
    (Finset.mem_filter.mp d.property).1 he (congrArg Subtype.val hd)

end OMA.S_oeis_a197988
