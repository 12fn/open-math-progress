import CanonicalRoot
namespace OMA.A198014Work
open OMA.S_oeis_a198014

abbrev mirror (M : MapData) : MapData := ⟨M.size,M.flip,M.turn.symm,M.flip M.root⟩

theorem orbit_inverse {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r.symm d=orbit r d := by
  ext e
  rw [mem_orbit,mem_orbit]
  change (r⁻¹).SameCycle d e ↔ r.SameCycle d e
  exact Equiv.Perm.sameCycle_inv

theorem orbits_inverse {k : ℕ} (r : Equiv.Perm (Fin k)) : orbits r.symm=orbits r := by
  unfold orbits
  congr 1
  funext d
  exact orbit_inverse r d

theorem orbits_image_of_commuting {k l : ℕ} (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
    (h : Fin k ≃ Fin l) (hh : ∀ d, h (r d)=s (h d)) :
    orbits s=(orbits r).image (fun F => F.image h) := by
  ext F
  constructor
  · intro hF
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hF
    refine Finset.mem_image.mpr ⟨orbit r (h.symm d),orbit_mem_orbits _ _,?_⟩
    rw [← orbit_image_of_commuting r s h hh,h.apply_symm_apply]
  · intro hF
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hG
    rw [← orbit_image_of_commuting r s h hh]
    exact orbit_mem_orbits _ _

theorem mirror_face_commute {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (d : Fin M.size) :
    M.turn (face (mirror M) d)=(face M).symm (M.turn d) := by
  apply (face M).injective
  rw [(face M).apply_symm_apply]
  change M.turn (M.flip (M.turn (M.turn.symm (M.flip d))))=M.turn d
  rw [M.turn.apply_symm_apply,hf]

theorem mirror_face_cycle {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (d e : Fin M.size) :
    (face (mirror M)).SameCycle d e ↔ (face M).SameCycle (M.turn d) (M.turn e) := by
  constructor
  · intro hh
    exact (commuting_sameCycle (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf) hh).of_inv
  · intro hh
    have hi := inverse_commuting (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf)
    have hc := commuting_sameCycle (face M).symm (face (mirror M)) M.turn.symm hi hh.inv
    simpa using hc

theorem mirror_orbits {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) :
    orbits (face (mirror M))=(orbits (face M)).image (fun F => F.image M.turn.symm) := by
  have hi := inverse_commuting (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf)
  rw [orbits_image_of_commuting (face M).symm (face (mirror M)) M.turn.symm hi,orbits_inverse]

theorem mirror_outside_mem {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (d : Fin M.size) :
    d ∈ outside (mirror M) ↔ M.turn d ∈ outside M := by
  change (d ∈ orbit (face (mirror M)) (M.flip M.root)) ↔ M.turn d ∈ orbit (face M) M.root
  rw [mem_orbit,mirror_face_cycle hf,mem_orbit]
  have hr := (Equiv.Perm.SameCycle.refl (face M) M.root).apply_right
  change (face M).SameCycle (face M M.root) (M.turn d) ↔ (face M).SameCycle M.root (M.turn d)
  exact ⟨fun hh => hr.trans hh,fun hh => hr.symm.trans hh⟩

theorem mirror_outside {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) :
    outside (mirror M)=(outside M).image M.turn.symm := by
  ext d
  rw [mirror_outside_mem hf,Finset.mem_image]
  constructor
  · intro hd
    exact ⟨M.turn d,hd,M.turn.symm_apply_apply d⟩
  · rintro ⟨e,he,rfl⟩
    simpa using he

theorem mirror_inside {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) :
    inside (mirror M)=(inside M).image (fun F => F.image M.turn.symm) := by
  unfold inside
  rw [mirror_orbits hf,mirror_outside hf,Finset.image_erase (Finset.image_injective M.turn.symm.injective)]

theorem mirror_degree (M : MapData) (d : Fin M.size) : degree (mirror M) d=degree M d := by
  unfold degree
  exact congrArg Finset.card (orbit_inverse M.turn d)

theorem degree_sameCycle {M : MapData} {d e : Fin M.size} (h : M.turn.SameCycle d e) :
    degree M d=degree M e := congrArg Finset.card (orbit_eq_iff.mpr h)

theorem mirror_boundaryWord {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d)
    {d : Fin M.size} (hd : d ∈ outside M) :
    boundaryWord (mirror M) (M.turn.symm ((face M^((outside M).card-1)) d))=
      (boundaryWord M d).reverse := by
  let L := (outside M).card
  have hcard : (outside (mirror M)).card=L := by
    rw [mirror_outside hf,Finset.card_image_of_injective _ M.turn.symm.injective]
  have hi := inverse_commuting (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf)
  have hpow (i : ℕ) (hil : i<L) :
      ((face M).symm^i) ((face M^(L-1)) d)=(face M^(L-1-i)) d := by
    have heq : L-1=i+(L-1-i) := by omega
    nth_rw 1 [heq]
    rw [pow_add,Equiv.Perm.mul_apply]
    change (((face M)⁻¹^i)*(face M^i)) ((face M^(L-1-i)) d)=(face M^(L-1-i)) d
    rw [inv_pow,inv_mul_cancel]
    rfl
  apply List.ext_getElem (by simp only [boundaryWord_length,List.length_reverse,hcard]; rfl)
  intro i hi₁ hi₂
  have hil : i<L := by simpa only [List.length_reverse,boundaryWord_length] using hi₂
  simp only [boundaryWord,List.getElem_map,List.getElem_range,List.getElem_reverse,
    List.length_map,List.length_range]
  rw [← commuting_nat_pow (face M).symm (face (mirror M)) M.turn.symm hi,hpow i hil,mirror_degree]
  exact degree_sameCycle ((Equiv.Perm.SameCycle.refl M.turn _).symm_apply_left)

theorem orbit_family_closed {k : ℕ} (r : Equiv.Perm (Fin k)) {F : Finset (Fin k)}
    (hF : F ∈ orbits r) {d : Fin k} (hd : d ∈ F) : r d ∈ F := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hF
  exact mem_orbit.mpr (mem_orbit.mp hd).apply_right

theorem mirror_isPatch {M : MapData} {w : List ℕ} (h : IsPatch w M) : IsPatch w (mirror M) := by
  have hf (d : Fin M.size) : M.flip (M.flip d)=d := (h.1 d).1
  have ht : orbits (mirror M).turn=orbits M.turn := orbits_inverse M.turn
  have hi : Function.Injective (fun F : Finset (Fin M.size) => F.image M.turn.symm) :=
    Finset.image_injective M.turn.symm.injective
  have hcard (F : Finset (Fin M.size)) : (F.image M.turn.symm).card=F.card :=
    Finset.card_image_of_injective _ M.turn.symm.injective
  have ha : adjacent (mirror M)=adjacent M := by
    funext d e
    apply propext
    change ((M.turn⁻¹).SameCycle d e ∨ M.flip d=e) ↔ (M.turn.SameCycle d e ∨ M.flip d=e)
    rw [Equiv.Perm.sameCycle_inv]
  refine ⟨h.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro d hc
    exact h.2.1 d hc.of_inv
  · intro d e hc hc'
    exact h.2.2.1 d e hc.of_inv hc'.of_inv
  · rw [ha]
    exact h.2.2.2.1
  · rw [ht]
    exact h.2.2.2.2.1
  · intro v d e hd he
    have hav : avoiding (mirror M) v=avoiding M v := by
      funext a b
      apply propext
      change (¬ (M.turn⁻¹).SameCycle v a ∧ ¬ (M.turn⁻¹).SameCycle v b ∧ adjacent (mirror M) a b) ↔ _
      rw [Equiv.Perm.sameCycle_inv,Equiv.Perm.sameCycle_inv,ha]
      rfl
    rw [hav]
    exact h.2.2.2.2.2.1 v d e (fun hh => hd hh.inv) (fun hh => he hh.inv)
  · rw [ht,mirror_orbits hf,Finset.card_image_of_injective _ hi]
    exact h.2.2.2.2.2.2.1
  · intro d e hc hv
    apply M.turn.injective
    exact h.2.2.2.2.2.2.2.1 _ _ ((mirror_face_cycle hf d e).mp hc)
      hv.of_inv.apply_left.apply_right
  · intro d
    rw [mirror_degree]
    rcases h.2.2.2.2.2.2.2.2.1 d with hh | ⟨hh,e,he,hve⟩
    · exact Or.inl hh
    · refine Or.inr ⟨hh,M.turn.symm e,?_,hve.symm_apply_right.inv⟩
      rw [mirror_outside_mem hf,M.turn.apply_symm_apply]
      exact he
  · intro F hF
    rw [mirror_inside hf] at hF
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
    rw [hcard]
    exact h.2.2.2.2.2.2.2.2.2.1 G hG
  · rw [mirror_inside hf,Finset.filter_image]
    simp only [hcard]
    rw [Finset.card_image_of_injective _ hi]
    exact h.2.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨d,hd,F,hF,hF5,hFd⟩ := h.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨M.flip d,?_,F.image M.turn.symm,?_,hcard F |>.trans hF5,?_⟩
    · rw [mirror_outside_mem hf]
      exact mem_orbit.mpr (mem_orbit.mp hd).apply_right
    · rw [mirror_inside hf]
      exact Finset.mem_image.mpr ⟨F,hF,rfl⟩
    · change M.flip (M.flip d) ∈ F.image M.turn.symm
      rw [hf]
      apply Finset.mem_image.mpr
      refine ⟨M.turn d,?_,M.turn.symm_apply_apply d⟩
      have hh := orbit_family_closed (face M) (Finset.mem_of_mem_erase hF) hFd
      simpa only [face,Equiv.Perm.mul_apply,hf] using hh
  · obtain ⟨d,hd,hw⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
    let d' := M.turn.symm ((face M^((outside M).card-1)) d)
    refine ⟨d',?_,?_⟩
    · rw [mirror_outside_mem hf]
      change M.turn (M.turn.symm _) ∈ outside M
      rw [M.turn.apply_symm_apply]
      exact mem_orbit.mpr (mem_orbit.mp hd).pow_right
    · have hb : boundaryWord (mirror M) d'=(boundaryWord M d).reverse := mirror_boundaryWord hf hd
      rcases hw with hw | hw
      · exact Or.inr (hb.trans (congrArg List.reverse hw))
      · exact Or.inl (by rw [hb,hw,List.reverse_reverse])

theorem mirror_mirror {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) : mirror (mirror M)=M := by
  cases M with
  | mk sz fl tr rt =>
    change MapData.mk sz fl tr (fl (fl rt))=MapData.mk sz fl tr rt
    rw [hf]

theorem mirror_isomorphic (M : MapData) : Isomorphic M (mirror M) := by
  refine ⟨Equiv.refl _,fun _ => rfl,Or.inr ⟨fun _ => rfl,?_⟩⟩
  exact Equiv.Perm.SameCycle.refl _ _

end OMA.A198014Work
