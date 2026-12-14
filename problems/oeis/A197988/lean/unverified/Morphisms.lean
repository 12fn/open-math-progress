import NoZero

namespace OMA.S_oeis_a197988

lemma map_perm_pow {A B : Type*} (p : Equiv.Perm A) (q : Equiv.Perm B)
    (f : A → B) (h : ∀ a, f (p a) = q (f a)) (n : ℕ) (a : A) :
    f ((p^n) a) = (q^n) (f a) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [pow_succ', Equiv.Perm.mul_apply, h] using congrArg q ih

lemma map_perm_sameCycle {A B : Type*} [Finite A]
    (p : Equiv.Perm A) (q : Equiv.Perm B) (f : A → B)
    (h : ∀ a, f (p a) = q (f a)) {a b : A} (hab : p.SameCycle a b) :
    q.SameCycle (f a) (f b) := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  rw [map_perm_pow p q f h]
  exact ⟨(n:ℤ), by simp⟩

lemma map_connected_surjective {M N : MapData}
    (hn : ∀ d e, Relation.ReflTransGen (adjacent N) d e)
    (f : Fin M.size → Fin N.size)
    (ht : ∀ d, f (M.turn d) = N.turn (f d))
    (hf : ∀ d, f (M.flip d) = N.flip (f d)) : Function.Surjective f := by
  intro e
  have hpath := hn (f M.root) e
  induction hpath with
  | refl => exact ⟨M.root, rfl⟩
  | @tail d e _ hde ih =>
    obtain ⟨a, rfl⟩ := ih
    rcases hde with hde | hde
    · obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
      exact ⟨(M.turn^n) a, map_perm_pow _ _ _ ht _ _⟩
    · exact ⟨M.flip a, (hf a).trans hde⟩

lemma degree_sameCycle {M : MapData} {d e : Fin M.size}
    (h : M.turn.SameCycle d e) : degree M d = degree M e := by
  exact congrArg Finset.card (orbit_eq_of_mem M.turn d e ((mem_orbit _ _ _).2 h)).symm

lemma degree_three_turn_thrice {M : MapData} {d : Fin M.size} (hd : degree M d = 3) :
    M.turn (M.turn (M.turn d)) = d := by
  have hc := (BoundaryAudit.isCycleOn_orbit M.turn d).pow_card_apply (mem_own_orbit M.turn d)
  change (M.turn ^ degree M d) d = d at hc
  simpa [hd, pow_succ, Equiv.Perm.mul_apply] using hc

lemma degree_three_cycle {M : MapData} {d e : Fin M.size} (hd : degree M d = 3)
    (he : M.turn.SameCycle d e) : e=d ∨ e=M.turn d ∨ e=M.turn (M.turn d) := by
  have hc := BoundaryAudit.isCycleOn_orbit M.turn d
  obtain ⟨i, hi, hie⟩ := hc.exists_pow_eq (mem_own_orbit M.turn d) ((mem_orbit M.turn d e).2 he)
  change i < degree M d at hi
  rw [hd] at hi
  have hi' : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi' with rfl | rfl | rfl
  · exact Or.inl (by simpa using hie.symm)
  · exact Or.inr (Or.inl (by simpa using hie.symm))
  · exact Or.inr (Or.inr (by simpa [pow_two, Equiv.Perm.mul_apply] using hie.symm))

lemma turn_ne_of_degree_gt_one {M : MapData} {d : Fin M.size} (h : 1<degree M d) :
    M.turn d ≠ d := by
  intro he
  have ho : orbit M.turn d = {d} := by
    ext e
    simp only [mem_orbit, Finset.mem_singleton]
    constructor
    · intro hh
      obtain ⟨n, rfl⟩ := hh.exists_nat_pow_eq
      clear hh
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, he]
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl _ _
  have hh : degree M d=1 := by simp [degree, ho]
  omega

lemma degree_three_inverse_ne {M : MapData} {d : Fin M.size} (hd : degree M d=3) :
    M.turn d ≠ M.turn.symm d := by
  intro he
  have h2 : M.turn (M.turn d)=d := by rw [he]; exact M.turn.apply_symm_apply d
  have h3 := degree_three_turn_thrice hd
  rw [h2] at h3
  exact turn_ne_of_degree_gt_one (by omega) h3

end OMA.S_oeis_a197988
