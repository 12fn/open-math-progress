import LocalGeometry

namespace OMA.S_oeis_a197988

lemma turn_not_outside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn d ∉ outside M := by
  intro ht
  have he := hM.2.2.2.2.2.2.2.1 d (M.turn d)
    (((mem_orbit _ _ _).1 hd).symm.trans ((mem_orbit _ _ _).1 ht))
    ((Equiv.Perm.SameCycle.refl M.turn d).apply_right)
  have hdeg : 1<degree M d := by
    rcases hM.2.2.2.2.2.2.2.2.1 d with hh | ⟨hh,_⟩ <;> omega
  exact turn_ne_of_degree_gt_one hdeg he.symm

lemma inverse_turn_not_outside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn.symm d ∉ outside M := by
  intro ht
  have he := turn_not_outside hM ht
  exact he (by simpa using hd)

lemma inward_degree_three {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) (hdeg : degree M d=3) :
    degree M (M.flip (M.turn d))=3 := by
  have hn : M.flip (M.turn d) ∉ outside M := by
    intro he
    have hh := outside_apply he
    rw [face_inner hM hdeg] at hh
    exact inverse_turn_not_outside hM hd hh
  rcases hM.2.2.2.2.2.2.2.2.1 (M.flip (M.turn d)) with h | ⟨h,e,he,hs⟩
  · exact h
  · have hedeg : degree M e=2 := (degree_sameCycle hs).symm.trans h
    rcases degree_two_cycle hedeg hs.symm with hc | hc
    · exact False.elim (hn (hc ▸ he))
    · have hf : M.flip (M.turn e) = (face M).symm e := by
        apply (face M).injective
        simpa [face, Equiv.Perm.mul_apply, (hM.1 (M.turn e)).1] using degree_two_turn_twice hedeg
      have hh := congrArg M.flip hc
      rw [(hM.1 (M.turn d)).1,hf] at hh
      exact False.elim (turn_not_outside hM hd (hh.symm ▸ outside_symm_apply he))

structure FirstFrame (M : MapData) where
  x : Fin 9 → Fin M.size
  onBoundary : ∀ i, x i ∈ outside M
  next : ∀ i, face M (x i) = x (i+1)
  valence : ∀ i, degree M (x i) = if i.val % 3 = 2 then 3 else 2

lemma exists_firstFrame {M : MapData} (hM : IsPatch (boundary 1) M) :
    Nonempty (FirstFrame M) := by
  obtain ⟨d, hd, hw⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2
  have hcard : (outside M).card=9 := by simpa using outside_card hM
  let x : Fin 9 → Fin M.size := fun i => (face M ^ i.val) d
  have hmem (i : Fin 9) : x i ∈ outside M :=
    (mem_orbit _ _ _).2 (((mem_orbit _ _ _).1 hd).pow_right)
  have hperiod : (face M^9) d=d := by
    have hh := (BoundaryAudit.isCycleOn_orbit (face M) M.root).pow_card_apply hd
    change (face M ^ (outside M).card) d=d at hh
    simpa [hcard] using hh
  have hnext (i : Fin 9) : face M (x i)=x (i+1) := by
    fin_cases i <;> first | rfl | simpa [x, pow_succ', Equiv.Perm.mul_apply] using hperiod
  have hlist : boundaryWord M d = (List.range 9).map (fun j => degree M ((face M^j) d)) := by
    simp only [boundaryWord,hcard]
  rcases hw with hw | hw
  · have hh := hlist.symm.trans hw
    have h0 : degree M (x 0)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[0]?) hh
      simpa [boundary, side, x] using hh'
    have h1 : degree M (x 1)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[1]?) hh
      simpa [boundary, side, x] using hh'
    have h2 : degree M (x 2)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[2]?) hh
      simpa [boundary, side, x] using hh'
    have h3 : degree M (x 3)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[3]?) hh
      simpa [boundary, side, x] using hh'
    have h4 : degree M (x 4)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[4]?) hh
      simpa [boundary, side, x] using hh'
    have h5 : degree M (x 5)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[5]?) hh
      simpa [boundary, side, x] using hh'
    have h6 : degree M (x 6)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[6]?) hh
      simpa [boundary, side, x] using hh'
    have h7 : degree M (x 7)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[7]?) hh
      simpa [boundary, side, x] using hh'
    have h8 : degree M (x 8)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[8]?) hh
      simpa [boundary, side, x] using hh'
    refine ⟨⟨x, ?_, ?_, ?_⟩⟩
    · intro i; exact hmem _
    · intro i; exact hnext _
    · intro i; fin_cases i <;> simp_all
  · have hh := hlist.symm.trans hw
    have h0 : degree M (x 0)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[0]?) hh
      simpa [boundary, side, x] using hh'
    have h1 : degree M (x 1)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[1]?) hh
      simpa [boundary, side, x] using hh'
    have h2 : degree M (x 2)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[2]?) hh
      simpa [boundary, side, x] using hh'
    have h3 : degree M (x 3)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[3]?) hh
      simpa [boundary, side, x] using hh'
    have h4 : degree M (x 4)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[4]?) hh
      simpa [boundary, side, x] using hh'
    have h5 : degree M (x 5)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[5]?) hh
      simpa [boundary, side, x] using hh'
    have h6 : degree M (x 6)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[6]?) hh
      simpa [boundary, side, x] using hh'
    have h7 : degree M (x 7)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[7]?) hh
      simpa [boundary, side, x] using hh'
    have h8 : degree M (x 8)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[8]?) hh
      simpa [boundary, side, x] using hh'
    refine ⟨⟨fun i => x (i+1), ?_, ?_, ?_⟩⟩
    · intro i; exact hmem _
    · intro i; exact hnext _
    · intro i; fin_cases i <;> simp_all

namespace FirstFrame

variable {M : MapData} (B : FirstFrame M)

def corner (i : Fin 3) : Fin M.size := B.x ⟨3*i.val+2, by omega⟩
def inward (i : Fin 3) : Fin M.size := M.flip (M.turn (B.corner i))

lemma corner_mem (i : Fin 3) : B.corner i ∈ outside M := B.onBoundary _
lemma corner_degree (i : Fin 3) : degree M (B.corner i)=3 := by
  unfold corner
  rw [B.valence]
  simp

lemma inward_degree {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    degree M (B.inward i)=3 := inward_degree_three hM (B.corner_mem i) (B.corner_degree i)

lemma previous (i : Fin 9) : (face M).symm (B.x (i+1)) = B.x i := by
  rw [← B.next i]
  exact (face M).symm_apply_apply _

lemma reverse_step {word : List ℕ} (hM : IsPatch word M) (i : Fin 9) :
    face M (M.turn.symm (B.x (i+1))) = M.turn (B.x i) := by
  rw [face_reverse hM, B.previous]

lemma arc {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    (face M^4) (B.inward (i+1)) = M.turn (B.corner i) := by
  fin_cases i
  · have ha : degree M (B.x 4)=2 := by simpa using B.valence 4
    have hb : degree M (B.x 3)=2 := by simpa using B.valence 3
    change (face M^4) (M.flip (M.turn (B.corner 1))) = M.turn (B.corner 0)
    simp only [pow_succ', pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply]
    rw [face_inner hM (B.corner_degree 1)]
    change face M (face M (face M (M.turn.symm (B.x 5)))) = M.turn (B.x 2)
    have hr0 := B.reverse_step hM 4
    rw [show (4:Fin 9)+1=5 by decide] at hr0
    have hr1 := B.reverse_step hM 3
    rw [show (3:Fin 9)+1=4 by decide] at hr1
    have hr2 := B.reverse_step hM 2
    rw [show (2:Fin 9)+1=3 by decide] at hr2
    rw [hr0, ← degree_two_inverse ha, hr1, ← degree_two_inverse hb, hr2]
  · have ha : degree M (B.x 7)=2 := by simpa using B.valence 7
    have hb : degree M (B.x 6)=2 := by simpa using B.valence 6
    change (face M^4) (M.flip (M.turn (B.corner 2))) = M.turn (B.corner 1)
    simp only [pow_succ', pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply]
    rw [face_inner hM (B.corner_degree 2)]
    change face M (face M (face M (M.turn.symm (B.x 8)))) = M.turn (B.x 5)
    have hr0 := B.reverse_step hM 7
    rw [show (7:Fin 9)+1=8 by decide] at hr0
    have hr1 := B.reverse_step hM 6
    rw [show (6:Fin 9)+1=7 by decide] at hr1
    have hr2 := B.reverse_step hM 5
    rw [show (5:Fin 9)+1=6 by decide] at hr2
    rw [hr0, ← degree_two_inverse ha, hr1, ← degree_two_inverse hb, hr2]
  · have ha : degree M (B.x 1)=2 := by simpa using B.valence 1
    have hb : degree M (B.x 0)=2 := by simpa using B.valence 0
    change (face M^4) (M.flip (M.turn (B.corner 0))) = M.turn (B.corner 2)
    simp only [pow_succ', pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply]
    rw [face_inner hM (B.corner_degree 0)]
    change face M (face M (face M (M.turn.symm (B.x 2)))) = M.turn (B.x 8)
    have hr0 := B.reverse_step hM 1
    rw [show (1:Fin 9)+1=2 by decide] at hr0
    have hr1 := B.reverse_step hM 0
    rw [show (0:Fin 9)+1=1 by decide] at hr1
    have hr2 := B.reverse_step hM 8
    rw [show (8:Fin 9)+1=0 by decide] at hr2
    rw [hr0, ← degree_two_inverse ha, hr1, ← degree_two_inverse hb, hr2]

lemma power_eq (k : ℕ) (hk : k<9) : (face M^k) (B.x 0)=B.x ⟨k,hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), B.next]
    congr 1
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_mk, Fin.val_one]
    omega

lemma covers (hcard : (outside M).card=9) {d : Fin M.size} (hd : d ∈ outside M) :
    ∃ i, B.x i=d := by
  have hc := BoundaryAudit.isCycleOn_orbit (face M) M.root
  obtain ⟨k,hk,he⟩ := hc.exists_pow_eq (B.onBoundary 0) hd
  change k < (outside M).card at hk
  rw [hcard] at hk
  exact ⟨⟨k,hk⟩, (B.power_eq k hk).symm.trans he⟩

lemma flip_boundary (i : Fin 9) : M.flip (B.x i)=M.turn.symm (B.x (i+1)) := by
  apply M.turn.injective
  simpa [face,Equiv.Perm.mul_apply] using B.next i

lemma reverse_samecycle {word : List ℕ} (hM : IsPatch word M) :
    ∀ j : Fin 9, ∃ i : Fin 3,
      (face M).SameCycle (M.turn.symm (B.x j)) (M.turn (B.corner i)) := by
  have hs (j : Fin 9) : (face M).SameCycle (M.turn.symm (B.x (j+1))) (M.turn (B.x j)) := by
    rw [← B.reverse_step hM j]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  have h0 := hs 0
  rw [show (0:Fin 9)+1=1 by decide] at h0
  have hd0 : degree M (B.x 0)=2 := by simpa using B.valence 0
  rw [← degree_two_inverse hd0] at h0
  have h1 := hs 1
  rw [show (1:Fin 9)+1=2 by decide] at h1
  have hd1 : degree M (B.x 1)=2 := by simpa using B.valence 1
  rw [← degree_two_inverse hd1] at h1
  have h2 := hs 2
  rw [show (2:Fin 9)+1=3 by decide] at h2
  have h3 := hs 3
  rw [show (3:Fin 9)+1=4 by decide] at h3
  have hd3 : degree M (B.x 3)=2 := by simpa using B.valence 3
  rw [← degree_two_inverse hd3] at h3
  have h4 := hs 4
  rw [show (4:Fin 9)+1=5 by decide] at h4
  have hd4 : degree M (B.x 4)=2 := by simpa using B.valence 4
  rw [← degree_two_inverse hd4] at h4
  have h5 := hs 5
  rw [show (5:Fin 9)+1=6 by decide] at h5
  have h6 := hs 6
  rw [show (6:Fin 9)+1=7 by decide] at h6
  have hd6 : degree M (B.x 6)=2 := by simpa using B.valence 6
  rw [← degree_two_inverse hd6] at h6
  have h7 := hs 7
  rw [show (7:Fin 9)+1=8 by decide] at h7
  have hd7 : degree M (B.x 7)=2 := by simpa using B.valence 7
  rw [← degree_two_inverse hd7] at h7
  have h8 := hs 8
  rw [show (8:Fin 9)+1=0 by decide] at h8
  intro j
  fin_cases j
  · exact ⟨2,h8⟩
  · exact ⟨2,h0.trans h8⟩
  · exact ⟨2,h1.trans (h0.trans h8)⟩
  · exact ⟨0,h2⟩
  · exact ⟨0,h3.trans h2⟩
  · exact ⟨0,h4.trans (h3.trans h2)⟩
  · exact ⟨1,h5⟩
  · exact ⟨1,h6.trans h5⟩
  · exact ⟨1,h7.trans (h6.trans h5)⟩

lemma rim_supplies_pentagon (hM : IsPatch (boundary 1) M) :
    ∃ i : Fin 3, (orbit (face M) (M.turn (B.corner i))).card=5 := by
  obtain ⟨d,hd,F,hF,h5,hdf⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.1
  have hcard : (outside M).card=9 := by simpa using outside_card hM
  obtain ⟨j,rfl⟩ := B.covers hcard hd
  obtain ⟨i,hi⟩ := B.reverse_samecycle hM (j+1)
  rw [← B.flip_boundary j] at hi
  have horb : orbit (face M) (M.flip (B.x j)) = F := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hF).2
    exact orbit_eq_of_mem _ _ _ hdf
  refine ⟨i, ?_⟩
  have he := orbit_eq_of_mem (face M) (M.flip (B.x j)) (M.turn (B.corner i)) ((mem_orbit _ _ _).2 hi)
  rw [he,horb,h5]

lemma arc_alternatives {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    M.turn (B.inward i)=B.inward (i+1) ∨
    M.turn (M.flip (M.turn (B.inward i)))=B.inward (i+1) := by
  have hb := turn_not_outside hM (B.corner_mem i)
  have ha := B.arc hM i
  have hc := BoundaryAudit.isCycleOn_orbit (face M) (M.turn (B.corner i))
  have hp := hc.pow_card_apply (mem_own_orbit _ _)
  rcases face_cycle_inside hM hb with h5 | h6
  · left
    apply (face M^4).injective
    rw [ha]
    change (face M^4) (face M (M.turn (B.corner i))) = M.turn (B.corner i)
    rw [h5] at hp
    simpa [pow_succ, Equiv.Perm.mul_apply] using hp
  · right
    apply (face M^4).injective
    rw [ha]
    change (face M^4) ((face M^2) (M.turn (B.corner i))) = M.turn (B.corner i)
    rw [h6] at hp
    simpa only [show 6=4+2 by rfl, pow_add, Equiv.Perm.mul_apply] using hp

lemma arc_pentagon {word : List ℕ} (hM : IsPatch word M) (i : Fin 3)
    (hp : (orbit (face M) (M.turn (B.corner i))).card=5) :
    M.turn (B.inward i)=B.inward (i+1) := by
  apply (face M^4).injective
  rw [B.arc hM i]
  change (face M^4) (face M (M.turn (B.corner i))) = M.turn (B.corner i)
  have hh := (BoundaryAudit.isCycleOn_orbit (face M) (M.turn (B.corner i))).pow_card_apply
    (mem_own_orbit _ _)
  rw [hp] at hh
  simpa [pow_succ, Equiv.Perm.mul_apply] using hh

lemma all_arcs_pentagonal {word : List ℕ} (hM : IsPatch word M)
    (hp : ∃ i : Fin 3, M.turn (B.inward i)=B.inward (i+1)) :
    ∀ i : Fin 3, M.turn (B.inward i)=B.inward (i+1) := by
  obtain ⟨i,hi⟩ := hp
  have ha := B.arc_alternatives hM (i+1)
  have hb := B.arc_alternatives hM (i+2)
  have hmod1 : (i+1)+1=i+2 := by omega
  have hmod2 : (i+2)+1=i := by omega
  rw [hmod1] at ha
  rw [hmod2] at hb
  have h := pentagon_triangle_forces_three hM (B.inward i) (B.inward (i+1)) (B.inward (i+2))
    (B.inward_degree hM i) (B.inward_degree hM (i+2)) hi ha hb
  intro j
  have hj : j=i ∨ j=i+1 ∨ j=i+2 := by omega
  rcases hj with rfl | rfl | rfl
  · exact hi
  · simpa only [hmod1] using h.1
  · simpa only [hmod2] using h.2

end FirstFrame
end OMA.S_oeis_a197988
