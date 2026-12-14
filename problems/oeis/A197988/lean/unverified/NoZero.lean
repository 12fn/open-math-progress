import Structural
import BoundaryAudit

namespace OMA.S_oeis_a197988

lemma degree_two_cycle {M : MapData} {d e : Fin M.size} (hd : degree M d = 2)
    (he : M.turn.SameCycle d e) : e = d ∨ e = M.turn d := by
  have hc := BoundaryAudit.isCycleOn_orbit M.turn d
  obtain ⟨i, hi, hie⟩ := hc.exists_pow_eq (mem_own_orbit M.turn d) ((mem_orbit M.turn d e).2 he)
  change i < degree M d at hi
  rw [hd] at hi
  have hi' : i=0 ∨ i=1 := by omega
  rcases hi' with rfl | rfl
  · exact Or.inl (by simpa using hie.symm)
  · exact Or.inr (by simpa using hie.symm)

lemma degree_two_turn_twice {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn (M.turn d) = d := by
  have hc := (BoundaryAudit.isCycleOn_orbit M.turn d).pow_card_apply (mem_own_orbit M.turn d)
  change (M.turn ^ degree M d) d = d at hc
  simpa [hd, pow_two, Equiv.Perm.mul_apply] using hc

lemma degree_two_inverse {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn.symm d = M.turn d := by
  apply M.turn.injective
  simpa using (degree_two_turn_twice hd).symm

lemma outside_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    face M d ∈ outside M := by
  exact (mem_orbit _ _ _).2 ((mem_orbit _ _ _).1 hd).apply_right

lemma outside_symm_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    (face M).symm d ∈ outside M := by
  exact (mem_orbit _ _ _).2 ((mem_orbit _ _ _).1 hd).symm_apply_right

lemma size_le_twice_boundary_of_degree_two {word : List ℕ} {M : MapData}
    (hm : IsPatch word M) (hd : ∀ d ∈ outside M, degree M d = 2) :
    M.size ≤ 2 * (outside M).card := by
  let U := (outside M).biUnion (orbit M.turn)
  have hu (d : Fin M.size) : d ∈ U ↔ ∃ e ∈ outside M, M.turn.SameCycle e d := by
    simp [U, mem_orbit]
  have hb {d : Fin M.size} (h : d ∈ outside M) : d ∈ U :=
    (hu d).2 ⟨d,h,Equiv.Perm.SameCycle.refl _ _⟩
  have ht {d e : Fin M.size} (hd' : d ∈ U) (he : M.turn.SameCycle d e) : e ∈ U := by
    obtain ⟨a,ha,had⟩ := (hu d).1 hd'
    exact (hu e).2 ⟨a,ha,had.trans he⟩
  have hf {d : Fin M.size} (hd' : d ∈ U) : M.flip d ∈ U := by
    obtain ⟨a,ha,had⟩ := (hu d).1 hd'
    rcases degree_two_cycle (hd a ha) had with hd_eq | hd_eq
    · subst d
      have hfa : M.flip a = M.turn (face M a) := by
        rw [← degree_two_inverse (hd _ (outside_apply ha))]
        simp [face, Equiv.Perm.mul_apply]
      rw [hfa]
      exact (hu _).2 ⟨face M a, outside_apply ha, (Equiv.Perm.SameCycle.refl _ _).apply_right⟩
    · rw [hd_eq]
      have hfa : M.flip (M.turn a) = (face M).symm a := by
        apply (face M).injective
        simpa [face, Equiv.Perm.mul_apply, (hm.1 (M.turn a)).1] using degree_two_turn_twice (hd a ha)
      rw [hfa]
      exact hb (outside_symm_apply ha)
  have hall : ∀ d : Fin M.size, d ∈ U := by
    intro d
    have hc := hm.2.2.2.1 M.root d
    have hr : M.root ∈ U := hb (mem_own_orbit _ _)
    induction hc with
    | refl => exact hr
    | @tail e f _ hef ih =>
      rcases hef with hturn | hflip
      · exact ht ih hturn
      · rw [← hflip]; exact hf ih
  have heq : U = Finset.univ := Finset.eq_univ_of_forall hall
  have hcard : U.card ≤ ∑ d ∈ outside M, (orbit M.turn d).card := Finset.card_biUnion_le
  rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
  have hs : (∑ d ∈ outside M, (orbit M.turn d).card) = 2 * (outside M).card := by
    change (∑ d ∈ outside M, degree M d) = _
    rw [Finset.sum_congr rfl (fun d h => hd d h)]
    simp [mul_comm]
  omega

lemma no_zero_patch (M : MapData) : ¬ IsPatch (boundary 0) M := by
  intro hm
  obtain ⟨d,hd,hw⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.2
  have hword : boundaryWord M d = [2,2,2] := by
    rcases hw with hw | hw <;> simpa [boundary, side] using hw
  have hc := BoundaryAudit.count_boundaryWord M d hd
  rw [hword] at hc
  have ho := outside_card hm
  have heq : (outside M).filter (fun e => degree M e = 2) = outside M := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    norm_num at hc ho
    omega
  have hh : ∀ e ∈ outside M, degree M e = 2 := by
    intro e he
    rw [← heq] at he
    exact (Finset.mem_filter.mp he).2
  have hu := size_le_twice_boundary_of_degree_two hm hh
  have hl := size_lower_bound hm
  omega

lemma classes_zero_isEmpty : IsEmpty (Classes (boundary 0)) := by
  constructor
  intro c
  exact Quot.inductionOn c (fun P => no_zero_patch P.val P.property)

end OMA.S_oeis_a197988
