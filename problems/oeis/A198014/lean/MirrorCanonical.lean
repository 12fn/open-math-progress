import ReflectionRigidity
import Chirality
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem reverse_index_sum (n i : ℕ) (hi : i<6*n+7) :
    (i+(6*n+6-((4*n+4+i)%(6*n+7))))%(6*n+7)=2*n+2 := by
  have hm : (4*n+4+i)%(6*n+7)=
      if 4*n+4+i<6*n+7 then 4*n+4+i else 4*n+4+i-(6*n+7) := by
    split_ifs with hh
    · exact Nat.mod_eq_of_lt hh
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  split_ifs with hh
  · have he : i+(6*n+6-(4*n+4+i))=2*n+2 := by omega
    rw [he,Nat.mod_eq_of_lt (by omega)]
  · have he : i+(6*n+6-(4*n+4+i-(6*n+7)))=(6*n+7)+(2*n+2) := by omega
    rw [he,Nat.add_mod]
    simp only [Nat.mod_self,zero_add,Nat.mod_eq_of_lt (show 2*n+2<6*n+7 by omega)]

theorem mirror_canonical_start {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    M.turn.symm ((face M^(2*n+2)) d) ∈ outside (mirror M) ∧
      boundaryWord (mirror M) (M.turn.symm ((face M^(2*n+2)) d))=boundary n := by
  have hf (x : Fin M.size) := (h.1 x).1
  have ho : orbit (face M) d=outside M := orbit_eq_iff.mpr (mem_orbit.mp hd).symm
  have hc : (orbit (face M) d).card=6*n+7 := ho ▸ outside_card_boundary h
  constructor
  · rw [mirror_outside_mem hf,M.turn.apply_symm_apply]
    exact mem_orbit.mpr (mem_orbit.mp hd).pow_right
  · apply boundaryWord_of_coordinates (mirror_isPatch h)
    intro i hi
    let j := 6*n+6-((4*n+4+i)%(6*n+7))
    have hj : j<6*n+7 := by dsimp [j]; omega
    have hp : ((face M).symm^i) ((face M^(2*n+2)) d)=(face M^j) d := by
      apply (face M^i).injective
      have hcancel : (face M^i) (((face M).symm^i) ((face M^(2*n+2)) d))=(face M^(2*n+2)) d := by
        change ((face M^i)*((face M)⁻¹^i)) ((face M^(2*n+2)) d)=(face M^(2*n+2)) d
        rw [inv_pow,mul_inv_cancel]
        rfl
      rw [hcancel,← Equiv.Perm.mul_apply,← pow_add]
      apply (orbit_isCycleOn (face M) d).pow_apply_eq_pow_apply (self_mem_orbit _ _) |>.mpr
      change (2*n+2)%(orbit (face M) d).card=(i+j)%(orbit (face M) d).card
      rw [hc,Nat.mod_eq_of_lt (show 2*n+2<6*n+7 by omega)]
      exact (reverse_index_sum n i hi).symm
    rw [mirror_degree]
    have hv := degree_sameCycle (M := M)
      (Equiv.Perm.SameCycle.refl M.turn (((face (mirror M))^i) (M.turn.symm ((face M^(2*n+2)) d)))).apply_right
    rw [hv,commuting_nat_pow (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf),
      M.turn.apply_symm_apply,hp,degree_from_boundaryWord h hd hw,Nat.mod_eq_of_lt hj]
    simp only [j,boundary_reflection n i hi]

theorem reversing_canonical_image {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    M.turn (h d)=(face M^(2*n+2)) d := by
  have hm := mirror_canonical_start hM hd hw
  have he := canonical_start_preserved hM (mirror_isPatch hM) hn h hf ht
    ((negative_face_iff (fun x => (hM.1 x).1) _).mp hr) hd hm.1 hw hm.2
  rw [he,M.turn.apply_symm_apply]

theorem reversing_boundary_step {M : MapData} (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, M.flip (M.flip x)=x)
    (hflip : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x)) (d : Fin M.size) :
    M.turn (h (face M d))=(face M).symm (M.turn (h d)) := by
  apply (face M).injective
  rw [(face M).apply_symm_apply]
  change M.turn (M.flip (M.turn (h (M.turn (M.flip d)))))=M.turn (h d)
  rw [ht,M.turn.apply_symm_apply,hflip,hf]

theorem reversing_fixed_boundary_vertex {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    M.turn (h ((face M^(n+1)) d))=(face M^(n+1)) d := by
  have hp := commuting_nat_pow (face M) (face M).symm (fun x => M.turn (h x))
    (reversing_boundary_step h (fun x => (hM.1 x).1) hf ht) (n+1) d
  rw [hp,reversing_canonical_image hM hn h hf ht hr hd hw]
  have he : face M^(2*n+2)=face M^(n+1)*face M^(n+1) := by
    rw [← pow_add]
    congr 1 <;> omega
  rw [he,Equiv.Perm.mul_apply]
  change (((face M)⁻¹^(n+1))*(face M^(n+1))) ((face M^(n+1)) d)=(face M^(n+1)) d
  rw [inv_pow,inv_mul_cancel]
  rfl

end OMA.A198014Work
