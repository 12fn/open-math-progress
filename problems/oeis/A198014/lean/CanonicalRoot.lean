import BoundaryPattern
import Isomorphism
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem boundary_breaks (n i : ℕ) (hn : 0<n) (hi : i<6*n+7) :
    (¬ boundaryThree n i ∧ ¬ boundaryThree n ((i+1)%(6*n+7))) ↔
      i=0 ∨ i=2*n+1 ∨ i=4*n+4 := by
  rw [boundary_mod_step n i 1 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundary_short_corner (n i : ℕ) (hn : 0<n) (hi : i<6*n+7)
    (hi0 : ¬ boundaryThree n i) (hi1 : ¬ boundaryThree n ((i+1)%(6*n+7)))
    (hj0 : ¬ boundaryThree n ((i+(2*n+1))%(6*n+7)))
    (hj1 : ¬ boundaryThree n ((i+(2*n+2))%(6*n+7))) : i=0 := by
  have hA := (boundary_breaks n i hn hi).mp ⟨hi0,hi1⟩
  have hB : (i+(2*n+1))%(6*n+7)=0 ∨
      (i+(2*n+1))%(6*n+7)=2*n+1 ∨ (i+(2*n+1))%(6*n+7)=4*n+4 := by
    apply (boundary_breaks n _ hn (Nat.mod_lt _ (by omega))).mp
    refine ⟨hj0,?_⟩
    have heq : (((i+(2*n+1))%(6*n+7))+1)%(6*n+7)=(i+(2*n+2))%(6*n+7) := by
      rw [Nat.mod_add_mod]
      congr 1
    rw [heq]
    exact hj1
  rcases hA with hA | hA | hA
  · exact hA
  · rw [hA,Nat.mod_eq_of_lt (by omega)] at hB
    omega
  · rw [hA,Nat.mod_eq_of_lt (by omega)] at hB
    omega

theorem boundary_reflection (n i : ℕ) (hi : i<6*n+7) :
    boundaryThree n (6*n+6-((4*n+4+i)%(6*n+7))) ↔ boundaryThree n i := by
  have hm : (4*n+4+i)%(6*n+7)=
      if 4*n+4+i<6*n+7 then 4*n+4+i else 4*n+4+i-(6*n+7) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  unfold boundaryThree
  split_ifs <;> omega

theorem degree_from_boundaryWord {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) (i : ℕ) :
    degree M ((face M^i) d)=if boundaryThree n (i%(6*n+7)) then 3 else 2 := by
  have hL := outside_card_boundary h
  have hm : i%(6*n+7)<6*n+7 := Nat.mod_lt _ (by omega)
  have hg : degree M ((face M^i) d)=(boundaryWord M d)[i%(6*n+7)]! := by
    rw [← outside_pow_mod hd i,hL]
    exact (boundaryWord_get_degree d _ (by rw [hL]; exact hm)).symm
  rw [hg,hw,getElem!_pos _ _ (by rw [length_boundary]; exact hm)]
  exact boundary_get n _ hm

theorem canonical_start_unique {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hdw : boundaryWord M d=boundary n) (hew : boundaryWord M e=boundary n) : d=e := by
  obtain ⟨j,hj,hje⟩ := (orbit_isCycleOn (face M) M.root).exists_pow_eq hd he
  change j<(outside M).card at hj
  rw [outside_card_boundary h] at hj
  have ht (k : ℕ) (hk : k=0 ∨ k=1 ∨ k=2*n+1 ∨ k=2*n+2) :
      ¬ boundaryThree n ((j+k)%(6*n+7)) := by
    have he2 : degree M ((face M^k) e)=2 := by
      rw [degree_from_boundaryWord h he hew]
      have hkL : k<6*n+7 := by omega
      rw [Nat.mod_eq_of_lt hkL]
      have hnT : ¬ boundaryThree n k := by unfold boundaryThree; omega
      rw [if_neg hnT]
    have heq : (face M^(j+k)) d=(face M^k) e := by
      rw [Nat.add_comm,pow_add,Equiv.Perm.mul_apply,hje]
    rw [← heq,degree_from_boundaryWord h hd hdw] at he2
    intro hT
    rw [if_pos hT] at he2
    omega
  have hj0 : j=0 := boundary_short_corner n j hn hj
    (by simpa only [Nat.add_zero,Nat.mod_eq_of_lt hj] using ht 0 (Or.inl rfl))
    (ht 1 (Or.inr (Or.inl rfl)))
    (ht (2*n+1) (Or.inr (Or.inr (Or.inl rfl))))
    (ht (2*n+2) (Or.inr (Or.inr (Or.inr rfl))))
  simpa [hj0] using hje

theorem boundaryWord_of_coordinates {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (d : Fin M.size) (hc : ∀ i, i<6*n+7 → degree M ((face M^i) d)=
      if boundaryThree n i then 3 else 2) : boundaryWord M d=boundary n := by
  apply List.ext_getElem (by rw [boundaryWord_length,outside_card_boundary h,length_boundary])
  intro i hi hi'
  have hiL : i<6*n+7 := by simpa [length_boundary] using hi'
  have hg := boundaryWord_get_degree d i (by rw [outside_card_boundary h]; exact hiL)
  rw [getElem!_pos (boundaryWord M d) i hi] at hg
  exact hg.trans ((hc i hiL).trans (boundary_get n i hiL).symm)

theorem canonical_start_exists {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    ∃ d ∈ outside M, boundaryWord M d=boundary n := by
  obtain ⟨d,hd,hc⟩ := patch_boundary_coordinate h
  rcases hc with hc | hc
  · refine ⟨d,hd,boundaryWord_of_coordinates h d ?_⟩
    intro i hi
    rw [hc,Nat.mod_eq_of_lt hi]
  · let d' := (face M^(4*n+4)) d
    refine ⟨d',mem_orbit.mpr (mem_orbit.mp hd).pow_right,boundaryWord_of_coordinates h d' ?_⟩
    intro i hi
    have heq : (face M^i) d'=(face M^(4*n+4+i)) d := by
      dsimp only [d']
      rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_comm]
    rw [heq,hc]
    simp only [boundary_reflection n i hi]

theorem orbit_image_of_commuting {k l : ℕ} (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
    (h : Fin k ≃ Fin l) (hh : ∀ d, h (r d)=s (h d)) (d : Fin k) :
    orbit s (h d)=(orbit r d).image h := by
  ext e
  rw [mem_orbit,Finset.mem_image]
  constructor
  · intro he
    refine ⟨h.symm e,?_,h.apply_symm_apply e⟩
    apply mem_orbit.mpr
    have hc := commuting_sameCycle s r h.symm (inverse_commuting r s h hh) he
    simpa using hc
  · rintro ⟨x,hx,rfl⟩
    exact commuting_sameCycle r s h hh (mem_orbit.mp hx)

theorem degree_preserved {M N : MapData} (h : Fin M.size ≃ Fin N.size)
    (ht : ∀ d, h (M.turn d)=N.turn (h d)) (d : Fin M.size) :
    degree N (h d)=degree M d := by
  unfold degree
  rw [orbit_image_of_commuting M.turn N.turn h ht,Finset.card_image_of_injective _ h.injective]

theorem boundaryWord_preserved {M N : MapData} (h : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, h (M.flip d)=N.flip (h d))
    (ht : ∀ d, h (M.turn d)=N.turn (h d))
    (hc : (outside N).card=(outside M).card) (d : Fin M.size) :
    boundaryWord N (h d)=boundaryWord M d := by
  have hface (d : Fin M.size) : h (face M d)=face N (h d) := by
    simp only [face,Equiv.Perm.mul_apply,ht,hf]
  unfold boundaryWord
  rw [hc]
  apply List.map_congr_left
  intro i hi
  rw [← commuting_nat_pow (face M) (face N) h hface]
  exact degree_preserved h ht _

theorem oriented_automorphism_trivial {M : MapData} {n : ℕ} (hM : IsPatch (boundary n) M)
    (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ d, h (M.flip d)=M.flip (h d))
    (ht : ∀ d, h (M.turn d)=M.turn (h d))
    (hr : (face M).SameCycle (h M.root) M.root) : h=1 := by
  obtain ⟨d,hd,hw⟩ := canonical_start_exists hM
  have hhd : h d ∈ outside M := mem_orbit.mpr
    (hr.symm.trans (face_cycle_preserving h hf ht (mem_orbit.mp hd)))
  have hhw : boundaryWord M (h d)=boundary n := (boundaryWord_preserved h hf ht rfl d).trans hw
  have hd' : h d=d := canonical_start_unique hM hn hhd hd hhw hw
  exact oriented_map_ext hM h (Equiv.refl _) ht (fun _ => rfl) hf (fun _ => rfl) d hd'

end OMA.A198014Work
