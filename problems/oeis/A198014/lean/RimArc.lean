import BinaryRim
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem fin56_one_add_one {k : ℕ} [NeZero k] (hk : k=5 ∨ k=6) : (1:Fin k)+1=2 := by
  rcases hk with rfl | rfl <;> rfl

theorem fin56_two_add_one {k : ℕ} [NeZero k] (hk : k=5 ∨ k=6) : (2:Fin k)+1=3 := by
  rcases hk with rfl | rfl <;> rfl

theorem orbit_pow_mod {s : ℕ} (r : Equiv.Perm (Fin s)) (d : Fin s) (i : ℕ) :
    (r^(i%(orbit r d).card)) d=(r^i) d := by
  apply (orbit_isCycleOn r d).pow_apply_eq_pow_apply (self_mem_orbit _ _) |>.mpr
  simp only [Nat.ModEq,Nat.mod_mod]

theorem cycle_coordinate_step {s k : ℕ} [NeZero k] (r : Equiv.Perm (Fin s)) (d : Fin s)
    (hk : 1<k) (hc : (orbit r d).card=k) (i : Fin k) :
    (r^(i+1).val) d=r ((r^i.val) d) := by
  change (r^((i.val+(1%k))%k)) d=r ((r^i.val) d)
  have hm := orbit_pow_mod r d (i.val+1)
  rw [hc] at hm
  rw [Nat.mod_eq_of_lt hk,hm]
  simp only [pow_succ',Equiv.Perm.mul_apply]

theorem rim_arc_coordinates {M : MapData} {n k : ℕ} [NeZero k]
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size}
    (hi : orbit (face M) d ∈ inside M) (hr : RimEdge M d)
    (hc : (orbit (face M) d).card=k) (hk : k=5 ∨ k=6) :
    BinaryRimArc (fun i : Fin k => decide (RimEdge M ((face M^i.val) d))) := by
  let p (i : Fin k) := (face M^i.val) d
  let b (i : Fin k) := decide (RimEdge M (p i))
  have hs (i : Fin k) : p (i+1)=face M (p i) := cycle_coordinate_step _ _ (by omega) hc i
  have hs2 (i : Fin k) : p (i+2)=face M (face M (p i)) := by
    rw [show i+2=(i+1)+1 by rw [add_assoc,fin56_one_add_one hk],hs,hs]
  have hs3 (i : Fin k) : p (i+3)=face M (face M (face M (p i))) := by
    rw [show i+3=(i+2)+1 by rw [add_assoc,fin56_two_add_one hk],hs,hs2]
  have hp (i : Fin k) : p (i-1)=(face M).symm (p i) := by
    apply (face M).injective
    rw [(face M).apply_symm_apply,← hs,sub_add_cancel]
  have hinside (i : Fin k) : orbit (face M) (p i) ∈ inside M := by
    have heq : orbit (face M) (p i)=orbit (face M) d :=
      orbit_eq_iff.mpr ((Equiv.Perm.SameCycle.refl (face M) d).pow_right).symm
    rwa [heq]
  have hb : BinaryRimPattern b := by
    constructor
    · intro i hi'
      simp only [b,decide_eq_true_eq] at hi' ⊢
      rw [hs,hp]
      exact (rim_no_single_edge h hn hi').symm
    constructor
    · intro i hi' hi2
      simp only [b,decide_eq_true_eq] at hi' hi2 ⊢
      rw [hs2] at hi2
      apply rim_no_single_gap h hn (hinside (i+1))
      · rw [hs,(face M).symm_apply_apply]
        exact hi'
      · rw [hs]
        exact hi2
    · intro i
      simp only [b,decide_eq_true_eq,hs,hs2,hs3]
      rintro ⟨h0,h1,h2,h3⟩
      exact rim_no_four h hn (p i) h0 h1 h2 h3
  have hex : ∃ i,b i=true := ⟨0,by simpa only [b,p,Fin.val_zero,pow_zero,Equiv.Perm.one_apply,decide_eq_true_eq] using hr⟩
  rcases hk with rfl | rfl
  · exact binary_rim_five b hb hex
  · exact binary_rim_six b hb hex

theorem filter_orbit_image {s : ℕ} (r : Equiv.Perm (Fin s)) (d : Fin s)
    (P : Fin s → Prop) [DecidablePred P] :
    (orbit r d).filter P =
      (Finset.univ.filter (fun i : Fin (orbit r d).card => P ((r^i.val) d))).image
        (fun i => (r^i.val) d) := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨he,hP⟩
    obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn r d).exists_pow_eq (self_mem_orbit _ _) he
    exact ⟨⟨i,hi⟩,hie ▸ hP,hie⟩
  · rintro ⟨i,hP,rfl⟩
    exact ⟨mem_orbit.mpr (Equiv.Perm.SameCycle.refl r d).pow_right,hP⟩

theorem inner_face_rim_arc {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size}
    (hi : orbit (face M) d ∈ inside M) (hr : RimEdge M d) :
    ∃ s : Fin M.size,
      ((orbit (face M) d).filter (RimEdge M)={s,face M s}) ∨
      ((orbit (face M) d).filter (RimEdge M)={s,face M s,face M (face M s)}) := by
  let k := (orbit (face M) d).card
  have hk : k=5 ∨ k=6 := h.2.2.2.2.2.2.2.2.2.1 _ hi
  have hkpos : k≠0 := by omega
  letI : NeZero k := ⟨hkpos⟩
  let p (i : Fin k) := (face M^i.val) d
  have hs (i : Fin k) : p (i+1)=face M (p i) := cycle_coordinate_step _ _ (by omega) rfl i
  have hs2 (i : Fin k) : p (i+2)=face M (face M (p i)) := by
    rw [show i+2=(i+1)+1 by rw [add_assoc,fin56_one_add_one hk],hs,hs]
  obtain ⟨i,ha | ha⟩ := rim_arc_coordinates h hn hi hr rfl hk
  · refine ⟨p i,Or.inl ?_⟩
    have he : (Finset.univ.filter (fun j : Fin k => RimEdge M (p j)))={i,i+1} := by
      ext j
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
        decide_eq_true_eq] using ha j
    rw [filter_orbit_image]
    change (Finset.univ.filter (fun j : Fin k => RimEdge M (p j))).image p= _
    rw [he,Finset.image_insert,Finset.image_singleton,hs]
  · refine ⟨p i,Or.inr ?_⟩
    have he : (Finset.univ.filter (fun j : Fin k => RimEdge M (p j)))={i,i+1,i+2} := by
      ext j
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
        decide_eq_true_eq] using ha j
    rw [filter_orbit_image]
    change (Finset.univ.filter (fun j : Fin k => RimEdge M (p j))).image p= _
    rw [he,Finset.image_insert,Finset.image_insert,Finset.image_singleton,hs,hs2]

end OMA.A198014Work
