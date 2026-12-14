import MirrorCanonical
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem reflection_index_unique (n i : ℕ) (hi : i<6*n+7)
    (hh : (i+i)%(6*n+7)=2*n+2) : i=n+1 := by
  by_cases hs : i+i<6*n+7
  · rw [Nat.mod_eq_of_lt hs] at hh
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hh
    omega

theorem reversing_fixed_boundary_vertex_unique {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    {d e : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n)
    (he : e ∈ outside M) (hefix : M.turn (h e)=e) : e=(face M^(n+1)) d := by
  obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn (face M) M.root).exists_pow_eq hd he
  change i<(outside M).card at hi
  rw [outside_card_boundary hM] at hi
  have hp := commuting_nat_pow (face M) (face M).symm (fun x => M.turn (h x))
    (reversing_boundary_step h (fun x => (hM.1 x).1) hf ht) i d
  rw [hie,hefix,reversing_canonical_image hM hn h hf ht hr hd hw] at hp
  have hpow : (face M^(i+i)) d=(face M^(2*n+2)) d := by
    calc
      _ = (face M^i) e := by rw [pow_add,Equiv.Perm.mul_apply,hie]
      _ = (face M^i) (((face M).symm^i) ((face M^(2*n+2)) d)) := congrArg (face M^i) hp
      _ = _ := by
        change ((face M^i)*((face M)⁻¹^i)) ((face M^(2*n+2)) d)=(face M^(2*n+2)) d
        rw [inv_pow,mul_inv_cancel]
        rfl
  have hm := (orbit_isCycleOn (face M) M.root).pow_apply_eq_pow_apply hd |>.mp hpow
  change (i+i)%(outside M).card=(2*n+2)%(outside M).card at hm
  rw [outside_card_boundary hM,Nat.mod_eq_of_lt (show 2*n+2<6*n+7 by omega)] at hm
  rw [reflection_index_unique n i hi hm] at hie
  exact hie.symm

theorem axis_vertex_degree {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    degree M ((face M^(n+1)) d)=if n%2=1 then 3 else 2 := by
  rw [degree_from_boundaryWord hM hd hw,Nat.mod_eq_of_lt (show n+1<6*n+7 by omega)]
  have hh : boundaryThree n (n+1) ↔ n%2=1 := by unfold boundaryThree; omega
  simp only [hh]

theorem reversing_fixed_boundary_edge {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    h ((face M^(4*n+4)) d)=M.flip ((face M^(4*n+4)) d) := by
  apply M.turn.injective
  change M.turn (h ((face M^(4*n+4)) d))=face M ((face M^(4*n+4)) d)
  have hp := commuting_nat_pow (face M) (face M).symm (fun x => M.turn (h x))
    (reversing_boundary_step h (fun x => (hM.1 x).1) hf ht) (4*n+4) d
  rw [hp,reversing_canonical_image hM hn h hf ht hr hd hw]
  apply (face M^(4*n+4)).injective
  have hcancel : (face M^(4*n+4)) (((face M).symm^(4*n+4)) ((face M^(2*n+2)) d))=
      (face M^(2*n+2)) d := by
    change ((face M^(4*n+4))*((face M)⁻¹^(4*n+4))) ((face M^(2*n+2)) d)=(face M^(2*n+2)) d
    rw [inv_pow,mul_inv_cancel]
    rfl
  rw [hcancel]
  have heq : (face M^(4*n+4)) (face M ((face M^(4*n+4)) d))=(face M^(8*n+9)) d := by
    change ((face M^(4*n+4))*((face M)*(face M^(4*n+4)))) d=(face M^(8*n+9)) d
    rw [← pow_succ',← pow_add,show (4*n+4)+(4*n+4+1)=8*n+9 by omega]
  rw [heq]
  apply (orbit_isCycleOn (face M) M.root).pow_apply_eq_pow_apply hd |>.mpr
  change (2*n+2)%(outside M).card=(8*n+9)%(outside M).card
  rw [outside_card_boundary hM]
  have he : 8*n+9=(6*n+7)+(2*n+2) := by omega
  rw [he,Nat.add_mod]
  simp

end OMA.A198014Work
