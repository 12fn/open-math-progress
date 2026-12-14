import RimSymmetry

namespace OMA.S_oeis_a197988

lemma fixedPointFree_perm_card_three_orbit {A : Type*} [Fintype A]
    (hc : Fintype.card A=3) (p : Equiv.Perm A) (h : ∀ a, p a≠a) (a b : A) :
    ∃ j : ℕ, j<3 ∧ (p^j) a=b := by
  let e : A ≃ Fin 3 := (Fintype.equivFin A).trans (finCongr hc)
  let q : Equiv.Perm (Fin 3) := e.symm.trans (p.trans e)
  have hq : ∀ a, q a≠a := by
    intro a ha
    have hh := congrArg e.symm ha
    apply h (e.symm a)
    simpa [q] using hh
  have cert : ∀ q : Equiv.Perm (Fin 3), (∀ a, q a≠a) →
      ∀ a b, ∃ j : Fin 3, (q^j.val) a=b := by decide
  obtain ⟨j,hj⟩ := cert q hq (e a) (e b)
  refine ⟨j.val,j.isLt,?_⟩
  apply e.injective
  rw [map_perm_pow p q e (fun d => by simp [q])]
  exact hj

def meetsRim (M : MapData) (F : Finset (Fin M.size)) : Prop :=
  ∃ d ∈ outside M, M.flip d ∈ F

lemma maps_meetsRim {M N : MapData} (f : RimDirectIsomorphism M N)
    {F : Finset (Fin M.size)} (hF : meetsRim M F) : meetsRim N (F.image f.equiv) := by
  obtain ⟨d,hd,hdf⟩ := hF
  refine ⟨f.equiv d,f.maps_outside hd,?_⟩
  rw [← f.flip_eq]
  exact Finset.mem_image.mpr ⟨M.flip d,hdf,rfl⟩

lemma rotation_pentagons_on_rim {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1) :
    ∀ F ∈ inside M, F.card=5 → meetsRim M F := by
  classical
  let S := (inside M).filter (fun F => F.card=5)
  let A := {F // F ∈ S}
  let g : A → A := fun F => ⟨F.val.image f.equiv,Finset.mem_filter.mpr
    ⟨f.maps_inside (Finset.mem_filter.mp F.property).1,
      (Finset.card_image_of_injective F.val f.equiv.injective).trans (Finset.mem_filter.mp F.property).2⟩⟩
  have hg : Function.Bijective g := by
    apply Function.Injective.bijective_of_finite
    intro F G h
    apply Subtype.ext
    exact Finset.image_injective f.equiv.injective (congrArg Subtype.val h)
  let p : Equiv.Perm A := Equiv.ofBijective g hg
  have hp : ∀ F, p F≠F := by
    intro F h
    exact rim_direct_moves_pentagon hn hM f hf F.val (Finset.mem_filter.mp F.property).2
      (congrArg Subtype.val h)
  have hc : Fintype.card A=3 := by
    change Fintype.card S=3
    rw [Fintype.card_coe]
    exact hM.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d,hd,F,hF,h5,hdf⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.1
  let a : A := ⟨F,Finset.mem_filter.mpr ⟨hF,h5⟩⟩
  have hbase : meetsRim M a.val := ⟨d,hd,hdf⟩
  have hstep (j : ℕ) : meetsRim M ((p^j) a).val := by
    induction j with
    | zero => exact hbase
    | succ j ih =>
      simpa [p,g,pow_succ',Equiv.Perm.mul_apply] using maps_meetsRim f ih
  intro G hG hG5
  let b : A := ⟨G,Finset.mem_filter.mpr ⟨hG,hG5⟩⟩
  obtain ⟨j,_,hj⟩ := fixedPointFree_perm_card_three_orbit hc p hp a b
  simpa [hj,b] using hstep j

lemma commuting_power_at {A : Type*} (p q : Equiv.Perm A)
    (hcomm : ∀ a, q (p a)=p (q a)) (d : A) (k : ℕ) (hk : q d=(p^k) d)
    (j : ℕ) : (q^j) d=(p^(j*k)) d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,map_perm_pow p p q hcomm,hk,
      ← Equiv.Perm.mul_apply,← pow_add]
    congr 2
    ring

lemma rim_direct_boundary_shift {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M)
    {d : Fin M.size} (hd : d ∈ outside M) :
    f.equiv d=d ∨ f.equiv d=(face M^(2*n+1)) d ∨ f.equiv d=(face M^(2*(2*n+1))) d := by
  have hc := BoundaryAudit.isCycleOn_orbit (face M) M.root
  obtain ⟨k,hk,he⟩ := hc.exists_pow_eq hd (f.maps_outside hd)
  have hpow := commuting_power_at (face M) f.equiv
    (directIsomorphism_preserves_face f.toDirectIsomorphism) d k he.symm 3
  rw [rim_direct_cube hn hM f,Equiv.Perm.one_apply] at hpow
  have hdiv := (hc.pow_apply_eq hd).1 hpow.symm
  change (outside M).card ∣ 3*k at hdiv
  change k < (outside M).card at hk
  rw [outside_card hM] at hdiv hk
  have hdiv' : (2*n+1) ∣ k := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<3 by omega)
    convert hdiv using 1 <;> ring
  have hkmod : k%(2*n+1)=0 := Nat.mod_eq_zero_of_dvd hdiv'
  have hkcases : k=0 ∨ k=2*n+1 ∨ k=2*(2*n+1) := by
    obtain ⟨q,hq⟩ := hdiv'
    have hq3 : q<3 := (Nat.mul_lt_mul_left (show 0<2*n+1 by omega)).mp (by nlinarith [hk])
    have hqcases : q=0 ∨ q=1 ∨ q=2 := by omega
    rcases hqcases with rfl | rfl | rfl
    · exact Or.inl (by simpa using hq)
    · exact Or.inr (Or.inl (by simpa using hq))
    · exact Or.inr (Or.inr (by nlinarith [hq]))
  rcases hkcases with rfl | rfl | rfl
  · exact Or.inl (by simpa using he.symm)
  · exact Or.inr (Or.inl he.symm)
  · exact Or.inr (Or.inr he.symm)

lemma nontrivial_rim_direct_boundary_shift {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1)
    {d : Fin M.size} (hd : d ∈ outside M) :
    f.equiv d=(face M^(2*n+1)) d ∨ f.equiv d=(face M^(2*(2*n+1))) d := by
  exact (rim_direct_boundary_shift hn hM f hd).resolve_left (rim_direct_no_fixed_dart hM f hf d)

end OMA.S_oeis_a197988
