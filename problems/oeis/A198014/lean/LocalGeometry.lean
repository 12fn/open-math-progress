import Structure
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem orbit_isCycleOn {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    r.IsCycleOn (orbit r a) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro b hb
    exact mem_orbit.mpr (mem_orbit.mp hb).apply_right
  · intro b hb c hc hbc
    exact r.injective hbc
  · intro b hb
    refine ⟨r.symm b, ?_, r.apply_symm_apply b⟩
    exact mem_orbit.mpr (mem_orbit.mp hb).symm_apply_right
  · intro b hb c hc
    exact (mem_orbit.mp hb).symm.trans (mem_orbit.mp hc)

theorem pow_orbit_card {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    (r ^ (orbit r a).card) a = a :=
  (orbit_isCycleOn r a).pow_card_apply (self_mem_orbit r a)

theorem pow_eq_self_iff_degree_dvd (M : MapData) (d : Fin M.size) (j : ℕ) :
    (M.turn ^ j) d = d ↔ degree M d ∣ j := by
  exact (orbit_isCycleOn M.turn d).pow_apply_eq (self_mem_orbit M.turn d)

theorem turn_sq_of_degree_two {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn (M.turn d) = d := by
  have hh := pow_orbit_card M.turn d
  change (M.turn ^ degree M d) d = d at hh
  simpa [hd,pow_two,Equiv.Perm.mul_apply] using hh

theorem turn_inverse_of_degree_two {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn.symm d = M.turn d := by
  apply M.turn.injective
  rw [M.turn.apply_symm_apply, turn_sq_of_degree_two hd]

theorem inner_face_step_at_degree_two {M : MapData}
    (hf : ∀ d, M.flip (M.flip d) = d) {d : Fin M.size} (hd : degree M d = 2) :
    face M (M.flip d) = M.flip ((face M).symm d) := by
  have he : M.turn (M.flip ((face M).symm d)) = d :=
    (face M).apply_symm_apply d
  have hi : M.flip ((face M).symm d) = M.turn.symm d := by
    apply M.turn.injective
    rw [he,M.turn.apply_symm_apply]
  rw [hi,turn_inverse_of_degree_two hd]
  simp [face,Equiv.Perm.mul_apply,hf]

theorem inner_face_sameCycle_at_degree_two {M : MapData}
    (hf : ∀ d, M.flip (M.flip d) = d) {d : Fin M.size} (hd : degree M d = 2) :
    (face M).SameCycle (M.flip d) (M.flip ((face M).symm d)) := by
  rw [← inner_face_step_at_degree_two hf hd]
  exact (Equiv.Perm.SameCycle.refl _ _).apply_right

theorem orbit_pow_injective {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    Function.Injective (fun i : Fin (orbit r a).card => (r ^ i.val) a) := by
  intro i j hij
  have hh := ((orbit_isCycleOn r a).pow_apply_eq_pow_apply (self_mem_orbit r a)).mp hij
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hh

noncomputable def orbitEquiv {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    Fin (orbit r a).card ≃ {d // d ∈ orbit r a} :=
  Equiv.ofBijective
    (fun i => ⟨(r ^ i.val) a, mem_orbit.mpr (Equiv.Perm.SameCycle.refl r a).pow_right⟩)
    ⟨fun _ _ h => orbit_pow_injective r a (congrArg Subtype.val h), by
      intro d
      obtain ⟨i,hi,he⟩ := (orbit_isCycleOn r a).exists_pow_eq (self_mem_orbit r a) d.property
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩⟩

theorem reverse_boundary_chain {M : MapData}
    (hf : ∀ d, M.flip (M.flip d) = d) (d : Fin M.size) (k : ℕ)
    (hd : ∀ j, 0<j → j≤k → degree M ((face M ^ j) d) = 2) :
    (face M ^ k) (M.flip ((face M ^ k) d)) = M.flip d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := inner_face_step_at_degree_two hf (hd (k+1) (by omega) (by omega))
    have he : (face M).symm ((face M ^ (k+1)) d) = (face M ^ k) d := by
      rw [pow_succ',Equiv.Perm.mul_apply,Equiv.symm_apply_apply]
    rw [he] at hh
    nth_rw 1 [pow_succ]
    rw [Equiv.Perm.mul_apply,hh]
    exact ih (fun j hj hk => hd j hj (by omega))

theorem same_inner_face_along_boundary_chain {M : MapData}
    (hf : ∀ d, M.flip (M.flip d) = d) (d : Fin M.size) (k : ℕ)
    (hd : ∀ j, 0<j → j≤k → degree M ((face M ^ j) d) = 2) :
    (face M).SameCycle (M.flip d) (M.flip ((face M ^ k) d)) := by
  have hh := reverse_boundary_chain hf d k hd
  have hc := (Equiv.Perm.SameCycle.refl (face M) (M.flip ((face M ^ k) d))).pow_right (n := k)
  rw [hh] at hc
  exact hc.symm

end OMA.A198014Work
