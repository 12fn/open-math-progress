import NoChords
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem corner_face_shape {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M)
    (h1 : degree M (face M d)=2) (h2 : degree M (face M (face M d))=2)
    (h3 : degree M (face M (face M (face M d)))=3) :
    ((orbit (face M) (M.turn d)).card=5 ∧
      face M (M.turn d)=M.flip (M.turn (face M (face M (face M d))))) ∨
    ((orbit (face M) (M.turn d)).card=6 ∧
      face M (face M (M.turn d))=M.flip (M.turn (face M (face M (face M d))))) := by
  let f := face M
  let e := f (f (f d))
  let z := M.flip (M.turn e)
  let s := M.turn d
  have hflip (a : Fin M.size) : M.flip (M.flip a)=a := (h.1 a).1
  have hz1 : f z=M.flip (f (f d)) := by
    change M.turn (M.flip (M.flip (M.turn e)))=M.flip (f (f d))
    rw [hflip,flip_before_face]
    exact (degree_three_inverse h3).symm
  have hz2 : f (f z)=M.flip (f d) := by
    rw [hz1]
    have hh := inner_face_step_at_degree_two hflip h2
    simpa only [Equiv.symm_apply_apply] using hh
  have hz3 : f (f (f z))=M.flip d := by
    rw [hz2]
    have hh := inner_face_step_at_degree_two hflip h1
    simpa only [Equiv.symm_apply_apply] using hh
  have hz4 : (f^4) z=s := by
    change f (f (f (f z)))=s
    rw [hz3]
    change M.turn (M.flip (M.flip d))=M.turn d
    rw [hflip]
  have hsinside : orbit f s ∈ inside M := by
    apply Finset.mem_erase.mpr
    refine ⟨?_,orbit_mem_orbits _ _⟩
    intro hh
    apply turn_outside_not_outside h hd
    rw [← hh]
    exact self_mem_orbit _ _
  have hsize := h.2.2.2.2.2.2.2.2.2.1 _ hsinside
  have hperiod := pow_orbit_card f s
  rcases hsize with h5 | h6
  · refine Or.inl ⟨h5,?_⟩
    change f s=z
    apply (f^4).injective
    rw [hz4]
    have hp : (f^4) (f s)=(f^5) s := by simp [pow_succ,Equiv.Perm.mul_apply]
    rw [hp,← h5]
    exact hperiod
  · refine Or.inr ⟨h6,?_⟩
    change f (f s)=z
    apply (f^4).injective
    rw [hz4]
    have hp : (f^4) (f (f s))=(f^6) s := by simp [pow_succ,Equiv.Perm.mul_apply]
    rw [hp,← h6]
    exact hperiod

theorem patch_corner_exists {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) : ∃ d ∈ outside M, degree M d=3 ∧ degree M (face M d)=2 ∧
      degree M (face M (face M d))=2 ∧ degree M (face M (face M (face M d)))=3 := by
  obtain ⟨d,hd,hc⟩ := patch_boundary_coordinate h
  have hout (i : ℕ) : (face M^i) d ∈ outside M :=
    mem_orbit.mpr (mem_orbit.mp hd).pow_right
  have hplus (i j : ℕ) : (face M^j) ((face M^i) d)=(face M^(i+j)) d := by
    rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_comm]
  rcases hc with hc | hc
  · refine ⟨(face M^(6*n+6)) d,hout _,?_,?_,?_,?_⟩
    · rw [hc]
      have ht : boundaryThree n ((6*n+6)%(6*n+7)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold boundaryThree
        omega
      simp only [if_pos ht]
    · have heq : face M ((face M^(6*n+6)) d)=(face M^(6*n+7)) d := by
        simpa using hplus (6*n+6) 1
      rw [heq,hc]
      simp [boundaryThree]
    · have heq : face M (face M ((face M^(6*n+6)) d))=(face M^(6*n+8)) d := by
        simpa [pow_two,Equiv.Perm.mul_apply] using hplus (6*n+6) 2
      rw [heq,hc]
      have ht : ¬ boundaryThree n ((6*n+8)%(6*n+7)) := by
        rw [show 6*n+8=(6*n+7)+1 by omega,Nat.add_mod]
        simp only [Nat.mod_self,zero_add,Nat.mod_eq_of_lt (show 1<6*n+7 by omega)]
        unfold boundaryThree
        omega
      simp only [if_neg ht]
    · have heq : face M (face M (face M ((face M^(6*n+6)) d)))=(face M^(6*n+9)) d := by
        simpa [pow_succ,Equiv.Perm.mul_apply] using hplus (6*n+6) 3
      rw [heq,hc]
      have ht : boundaryThree n ((6*n+9)%(6*n+7)) := by
        rw [show 6*n+9=(6*n+7)+2 by omega,Nat.add_mod]
        simp only [Nat.mod_self,zero_add,Nat.mod_eq_of_lt (show 2<6*n+7 by omega)]
        unfold boundaryThree
        omega
      simp only [if_pos ht]
  · refine ⟨(face M^(6*n+4)) d,hout _,?_,?_,?_,?_⟩
    · rw [hc]
      have ht : boundaryThree n (6*n+6-(6*n+4)%(6*n+7)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold boundaryThree
        omega
      simp only [if_pos ht]
    · have heq : face M ((face M^(6*n+4)) d)=(face M^(6*n+5)) d := by
        simpa using hplus (6*n+4) 1
      rw [heq,hc]
      have ht : ¬ boundaryThree n (6*n+6-(6*n+5)%(6*n+7)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold boundaryThree
        omega
      simp only [if_neg ht]
    · have heq : face M (face M ((face M^(6*n+4)) d))=(face M^(6*n+6)) d := by
        simpa [pow_two,Equiv.Perm.mul_apply] using hplus (6*n+4) 2
      rw [heq,hc]
      have ht : ¬ boundaryThree n (6*n+6-(6*n+6)%(6*n+7)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold boundaryThree
        omega
      simp only [if_neg ht]
    · have heq : face M (face M (face M ((face M^(6*n+4)) d)))=(face M^(6*n+7)) d := by
        simpa [pow_succ,Equiv.Perm.mul_apply] using hplus (6*n+4) 3
      rw [heq,hc]
      have ht : boundaryThree n (6*n+6-(6*n+7)%(6*n+7)) := by
        rw [Nat.mod_self,Nat.sub_zero]
        unfold boundaryThree
        omega
      simp only [if_pos ht]

end OMA.A198014Work
