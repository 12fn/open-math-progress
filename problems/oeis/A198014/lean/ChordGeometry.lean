import FaceGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem degree_three_turn_cube {M : MapData} {d : Fin M.size} (hd : degree M d=3) :
    M.turn (M.turn (M.turn d)) = d := by
  have hh := pow_orbit_card M.turn d
  change (M.turn^degree M d) d=d at hh
  simpa [hd,pow_succ,Equiv.Perm.mul_apply] using hh

theorem degree_three_inverse {M : MapData} {d : Fin M.size} (hd : degree M d=3) :
    M.turn.symm d = M.turn (M.turn d) := by
  apply M.turn.injective
  rw [M.turn.apply_symm_apply,degree_three_turn_cube hd]

theorem degree_two_of_turn_square {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hs : M.turn (M.turn d)=d) : degree M d=2 := by
  have h23 := h.2.2.2.2.2.2.2.2.1 d
  rcases h23 with h3 | h2
  · have hh := degree_three_turn_cube h3
    rw [hs] at hh
    exact False.elim (turn_ne_self h d hh)
  · exact h2.1

theorem turn_outside_not_outside {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn d ∉ outside M := by
  intro ht
  have hh := h.2.2.2.2.2.2.2.1 d (M.turn d)
    ((mem_orbit.mp hd).symm.trans (mem_orbit.mp ht))
    (Equiv.Perm.SameCycle.refl M.turn d).apply_right
  exact turn_ne_self h d hh.symm

theorem outside_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    face M d ∈ outside M := mem_orbit.mpr (mem_orbit.mp hd).apply_right

theorem outside_symm_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    (face M).symm d ∈ outside M := mem_orbit.mpr (mem_orbit.mp hd).symm_apply_right

theorem outside_vertex_unique {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hv : M.turn.SameCycle d e) : d=e :=
  h.2.2.2.2.2.2.2.1 d e ((mem_orbit.mp hd).symm.trans (mem_orbit.mp he)) hv

theorem flip_before_face {M : MapData} (d : Fin M.size) :
    M.flip d = M.turn.symm (face M d) := by simp [face,Equiv.Perm.mul_apply]

theorem flip_before_inverse {M : MapData} (d : Fin M.size) :
    M.flip ((face M).symm d) = M.turn.symm d := by
  rw [flip_before_face,(face M).apply_symm_apply]

theorem chord_step {M : MapData} {w : List ℕ} (h : IsPatch w M)
    (h33 : ∀ d ∈ outside M, degree M d=3 → degree M (face M d)=2)
    (h222 : ∀ d ∈ outside M, degree M d=2 → degree M (face M d)=2 →
      degree M (face M (face M d)) ≠ 2)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hd3 : degree M d=3) (he3 : degree M e=3)
    (hch : M.flip (M.turn d) = M.turn e) :
    degree M (face M (face M d)) = 3 ∧
      degree M ((face M).symm ((face M).symm e)) = 3 ∧
      M.flip (M.turn (face M (face M d))) =
        M.turn ((face M).symm ((face M).symm e)) := by
  let f := face M
  let a := f d
  let b := f.symm e
  let p := f a
  let c := f.symm b
  let s := M.turn d
  have ha : a ∈ outside M := outside_apply hd
  have hb : b ∈ outside M := outside_symm_apply he
  have hp : p ∈ outside M := outside_apply ha
  have hc : c ∈ outside M := outside_symm_apply hb
  have ha2 : degree M a=2 := h33 d hd hd3
  have hb2 : degree M b=2 := by
    rcases h.2.2.2.2.2.2.2.2.1 b with h3 | h2
    · have hh := h33 b hb h3
      have hbe : f b=e := f.apply_symm_apply e
      change degree M (f b)=2 at hh
      rw [hbe,he3] at hh
      omega
    · exact h2.1
  have hf (x : Fin M.size) : M.flip (M.flip x)=x := (h.1 x).1
  have hs1 : f s = M.flip b := by
    change M.turn (M.flip (M.turn d)) = M.flip (f.symm e)
    rw [hch,flip_before_inverse,degree_three_inverse he3]
  have hs2 : f (f s) = M.flip c := by
    rw [hs1]
    change face M (M.flip b) = M.flip ((face M).symm b)
    exact inner_face_step_at_degree_two hf hb2
  have hback : f (f (M.flip a)) = s := by
    have hh := inner_face_step_at_degree_two hf ha2
    have had : f.symm a=d := f.symm_apply_apply d
    change f (M.flip a)=M.flip (f.symm a) at hh
    rw [hh,had]
    change M.turn (M.flip (M.flip d))=M.turn d
    rw [hf]
  have hsinside : orbit f s ∈ inside M := by
    apply Finset.mem_erase.mpr
    refine ⟨?_,orbit_mem_orbits _ _⟩
    intro hh
    have hh' : s ∈ outside M := by rw [← hh]; exact self_mem_orbit _ _
    exact turn_outside_not_outside h hd hh'
  have hsize := h.2.2.2.2.2.2.2.2.2.1 _ hsinside
  have hperiod := pow_orbit_card f s
  have hp2impossible (hp2 : degree M p=2) (hct : M.turn c = M.flip p) : False := by
    have hcp : c=f p := by
      apply outside_vertex_unique h hc (outside_apply hp)
      have h1 := (Equiv.Perm.SameCycle.refl M.turn c).apply_right
      rw [hct,flip_before_face] at h1
      exact h1.trans ((Equiv.Perm.SameCycle.refl M.turn (f p)).symm_apply_right).symm
    have hc2 : degree M c=2 := by
      apply degree_two_of_turn_square h
      rw [hct,flip_before_face,← hcp,M.turn.apply_symm_apply]
    have hh := h222 a ha ha2 hp2
    change degree M (f p) ≠ 2 at hh
    exact hh (hcp ▸ hc2)
  rcases hsize with h5 | h6
  · rw [h5] at hperiod
    have heq : M.turn c = M.flip a := by
      apply (f^2).injective
      have hpow : (f^2) (M.turn c) = (f^5) s := by
        change f (f (M.turn c)) = _
        rw [show M.turn c=f (M.flip c) by change M.turn c=M.turn (M.flip (M.flip c)); rw [hf],← hs2]
        simp [pow_succ,Equiv.Perm.mul_apply]
      rw [hpow,hperiod]
      exact hback.symm
    have hcp : c=p := by
      apply outside_vertex_unique h hc hp
      have h1 := (Equiv.Perm.SameCycle.refl M.turn c).apply_right
      rw [heq,flip_before_face] at h1
      exact h1.trans ((Equiv.Perm.SameCycle.refl M.turn p).symm_apply_right).symm
    have hp2 : degree M p=2 := by
      apply degree_two_of_turn_square h
      rw [← hcp,heq,flip_before_face]
      change M.turn (M.turn.symm p)=c
      rw [M.turn.apply_symm_apply,hcp]
    have hb_eq : f p=b := by rw [← hcp]; exact f.apply_symm_apply b
    have hh := h222 a ha ha2 hp2
    exact False.elim (hh (by change degree M (f p)=2; rw [hb_eq,hb2]))
  · rw [h6] at hperiod
    have heq : M.flip (M.turn c) = M.turn.symm (M.turn.symm p) := by
      have hfc : f (M.turn c)=M.flip a := by
        apply (f^2).injective
        have hpow : (f^2) (f (M.turn c))=(f^6) s := by
          change f (f (f (M.turn c)))=_
          rw [show M.turn c=f (M.flip c) by change M.turn c=M.turn (M.flip (M.flip c)); rw [hf],← hs2]
          simp [pow_succ,Equiv.Perm.mul_apply]
        rw [hpow,hperiod]
        exact hback.symm
      apply M.turn.injective
      rw [M.turn.apply_symm_apply]
      change f (M.turn c)=M.turn.symm p
      rw [hfc,flip_before_face]
    have hp3 : degree M p=3 := by
      rcases h.2.2.2.2.2.2.2.2.1 p with h3 | h2
      · exact h3
      · have hi : M.turn.symm (M.turn.symm p)=p := by
          rw [turn_inverse_of_degree_two h2.1,M.turn.symm_apply_apply]
        rw [hi] at heq
        have hct : M.turn c=M.flip p := by rw [← heq,hf]
        exact False.elim (hp2impossible h2.1 hct)
    have hi : M.turn.symm (M.turn.symm p)=M.turn p := by
      rw [degree_three_inverse hp3,M.turn.symm_apply_apply]
    rw [hi] at heq
    have hc3 : degree M c=3 := by
      rcases h.2.2.2.2.2.2.2.2.1 c with h3 | h2
      · exact h3
      · have hh : M.flip (M.turn c)=f.symm c := by
          rw [← turn_inverse_of_degree_two h2.1,← flip_before_inverse,hf]
        rw [hh] at heq
        exact False.elim (turn_outside_not_outside h hp (heq ▸ outside_symm_apply hc))
    refine ⟨hp3,hc3,?_⟩
    change M.flip (M.turn p)=M.turn c
    rw [← heq,hf]

theorem no_chord_of_odd_boundary {M : MapData} {w : List ℕ} (h : IsPatch w M)
    (h33 : ∀ d ∈ outside M, degree M d=3 → degree M (face M d)=2)
    (h222 : ∀ d ∈ outside M, degree M d=2 → degree M (face M d)=2 →
      degree M (face M (face M d)) ≠ 2)
    (hodd : Odd (outside M).card)
    (h2 : ∃ z ∈ outside M, degree M z=2)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hd3 : degree M d=3) (he3 : degree M e=3) :
    M.flip (M.turn d) ≠ M.turn e := by
  intro hch
  let f := face M
  have hop (a : Fin M.size) (ha : a ∈ outside M) (k : ℕ) : (f^k) a ∈ outside M :=
    mem_orbit.mpr (mem_orbit.mp ha).pow_right
  have hoi (a : Fin M.size) (ha : a ∈ outside M) (k : ℕ) : (f.symm^k) a ∈ outside M :=
    mem_orbit.mpr (mem_orbit.mp ha).inv.pow_right.of_inv
  have hh : ∀ k : ℕ, degree M ((f^(2*k)) d)=3 ∧ degree M ((f.symm^(2*k)) e)=3 ∧
      M.flip (M.turn ((f^(2*k)) d))=M.turn ((f.symm^(2*k)) e) := by
    intro k
    induction k with
    | zero => simpa using And.intro hd3 (And.intro he3 hch)
    | succ k ih =>
      have hs := chord_step h h33 h222 (hop d hd (2*k)) (hoi e he (2*k)) ih.1 ih.2.1 ih.2.2
      have heq : 2*(k+1)=2+2*k := by omega
      simpa only [heq,pow_add,pow_two,Equiv.Perm.mul_apply] using hs
  obtain ⟨z,hz,hz2⟩ := h2
  have hdz := (mem_orbit.mp hd).symm.trans (mem_orbit.mp hz)
  obtain ⟨j,hj⟩ := hdz.exists_nat_pow_eq
  have hL : (orbit f d).card=(outside M).card :=
    congrArg Finset.card (orbit_eq_iff.mpr (mem_orbit.mp hd).symm)
  have hp : (f^(outside M).card) d=d := by rw [← hL]; exact pow_orbit_card f d
  have hpk : ∀ k : ℕ, (f^((outside M).card*k)) d=d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,pow_add,Equiv.Perm.mul_apply,hp,ih]
  obtain ⟨t,ht⟩ := hodd
  have heq : 2*(j*(t+1))=j+(outside M).card*j := by rw [ht]; ring
  have hdj := (hh (j*(t+1))).1
  rw [heq,pow_add,Equiv.Perm.mul_apply,hpk] at hdj
  change degree M ((face M^j) d)=3 at hdj
  rw [hj,hz2] at hdj
  omega

end OMA.A198014Work
