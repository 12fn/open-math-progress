import Morphisms

namespace OMA.S_oeis_a197988

lemma pentagon_triangle_forces_three {word : List ℕ} {M : MapData}
    (hM : IsPatch word M) (a b c : Fin M.size)
    (ha : degree M a=3) (hc : degree M c=3) (hab : M.turn a=b)
    (hbc : M.turn b=c ∨ M.turn (M.flip (M.turn b))=c)
    (hca : M.turn c=a ∨ M.turn (M.flip (M.turn c))=a) :
    M.turn b=c ∧ M.turn c=a := by
  have ha3 := degree_three_turn_thrice ha
  rcases hbc with hbc | hbc
  · refine ⟨hbc, ?_⟩
    simpa [hab,hbc] using ha3
  · rcases hca with hca | hca
    · have hc3 := degree_three_turn_thrice hc
      rw [hca,hab] at hc3
      exact ⟨hc3,hca⟩
    · have hi : M.flip (M.turn c)=M.turn b := by
        apply M.turn.injective
        rw [hca]
        simpa [hab] using ha3.symm
      have hi' : M.flip (M.turn b)=M.turn c := by rw [← hi, (hM.1 (M.turn c)).1]
      have h2 : M.turn (M.turn c)=c := by simpa only [hi'] using hbc
      have h3 := degree_three_turn_thrice hc
      rw [h2] at h3
      exact False.elim (turn_ne_of_degree_gt_one (by omega) h3)

lemma face_reverse {word : List ℕ} {M : MapData} (hM : IsPatch word M) (d : Fin M.size) :
    face M (M.turn.symm d) = M.turn ((face M).symm d) := by
  have he : M.flip (M.turn.symm d) = (face M).symm d := by
    apply (face M).injective
    simp [face, Equiv.Perm.mul_apply, (hM.1 (M.turn.symm d)).1]
  simpa [face, Equiv.Perm.mul_apply] using congrArg M.turn he

lemma face_inner {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : degree M d=3) :
    face M (M.flip (M.turn d)) = M.turn.symm d := by
  apply M.turn.injective
  simpa [face, Equiv.Perm.mul_apply, (hM.1 (M.turn d)).1] using degree_three_turn_thrice hd

lemma face_cycle_inside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∉ outside M) :
    (orbit (face M) d).card=5 ∨ (orbit (face M) d).card=6 := by
  apply hM.2.2.2.2.2.2.2.2.2.1
  apply Finset.mem_erase.mpr
  refine ⟨?_,orbit_mem_orbits _ _⟩
  intro he
  exact hd (he ▸ mem_own_orbit (face M) d)

lemma interior_no_four_cycle {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∉ outside M) : (face M^4) d ≠ d := by
  intro h4
  have hc := (BoundaryAudit.isCycleOn_orbit (face M) d).pow_apply_eq (n:=4) (mem_own_orbit _ _)
  have hdiv := hc.mp h4
  rcases face_cycle_inside hM hd with h | h <;> rw [h] at hdiv <;> norm_num at hdiv

end OMA.S_oeis_a197988
