import Physics

/-! Distance preservation and equality of the unordered images suffice.
No prior assumption of linearity or preservation of the origin is needed. -/
namespace Half
noncomputable section

def Sym (q : I → Plane) (f : Plane → Plane) : Prop :=
  (∀ u v, len2 (f u - f v) = len2 (u-v)) ∧ f '' Set.range q = Set.range q

structure Shape (x : V) : Prop where
  pos : 0 < x (0,false)
  posX : 0 < x (1,false)
  posY : 0 < x (1,true)
  away : ∀ a, 0 < rad x a
  separate : Function.Injective (rad x)

variable {x p : V} {w : P → V} {b : Mat ℝ} {f : Plane → Plane}

lemma shape (g : Good p w b) (hx : dist x p ≤ ρ) : Shape x := by
  have close (i) := (coordDist x p i).trans hx
  have pos (i) (h : 1 < 2*p i) : 0 < x i := by
    have k := (abs_le.mp (close i)).1
    unfold ρ at k
    linarith
  have near (a) : |rad x a - rad p a| ≤ 1/10^10 := by
    have coord (i) : |x i| ≤ 4 := by
      have t := plusB (close i) (g.coord i)
      rw [sub_add_cancel] at t
      exact t.trans (by norm_num [ρ])
    have sqb (i) := powerB (coord i) ((g.coord i).trans (show (3:ℝ) ≤ 4 by norm_num)) (close i) 2
    unfold rad
    rw [add_sub_add_comm]
    apply (plusB (sqb _) (sqb _)).trans
    norm_num [ρ]
  refine ⟨pos _ g.frame.2.1,pos _ g.frame.2.2.1,pos _ g.frame.2.2.2,?_,?_⟩
  · intro a
    linarith [(abs_le.mp (near a)).1, g.radius a]
  · intro a c he
    rcases g.gap a c with h|h
    · exact h
    · have z := minusB (near a) (near c)
      rw [he,show rad x c - rad p a - (rad x c - rad p c) = -(rad p a-rad p c) by ring,abs_neg] at z
      linarith

lemma len_pts (x : V) (i) : len2 (pts x i) = rad x i.1 := by
  rcases i with ⟨a,c⟩
  cases c <;> simp [len2,pts,base,rad]

lemma distinct (s : Shape x) : Function.Injective (pts x) := by
  rintro ⟨a,c⟩ ⟨l,u⟩ eq
  have h := congrArg len2 eq
  rw [len_pts,len_pts] at h
  have e : a = l := s.separate h
  subst l
  have hn : base x a ≠ -base x a := by
    intro t
    have h1 := congrArg Prod.fst t
    have h2 := congrArg Prod.snd t
    simp [base] at h1 h2
    have ha := s.away a
    unfold rad at ha
    rw [show x (a,false) = 0 by linarith,show x (a,true) = 0 by linarith] at ha
    norm_num at ha
  cases c <;> cases u <;> simp_all [pts, Ne.symm hn]

lemma neg_pt (x : V) (u : Plane) (h : u ∈ Set.range (pts x)) : -u ∈ Set.range (pts x) := by
  obtain ⟨⟨a,c⟩,rfl⟩ := h
  exact ⟨(a,!c),by cases c <;> simp [pts]⟩

lemma neg_range (x : V) : Neg.neg '' Set.range (pts x) = Set.range (pts x) := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact neg_pt _ _ hv
  · exact fun h => ⟨-u,neg_pt _ _ h,neg_neg u⟩

lemma atZero (h : Sym (pts x) f) : f 0 = 0 := by
  obtain ⟨m,_,best⟩ := Finset.exists_max_image Finset.univ
    (fun i => len2 (pts x i)) Finset.univ_nonempty
  have hh (z) (hz : z ∈ Set.range (pts x)) : len2 (z-f 0) ≤ len2 (pts x m) := by
    rw [← h.2] at hz
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hz
    rw [h.1,sub_zero]
    exact best i (Finset.mem_univ _)
  have a := hh _ (Set.mem_range_self m)
  have c := hh _ (neg_pt _ _ (Set.mem_range_self m))
  simp only [len2,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg] at a c
  ext <;> simp <;> nlinarith [sq_nonneg (f 0).1,sq_nonneg (f 0).2]

lemma samePair (s : Shape x) (h : Sym (pts x) f) (a : P) :
    f (base x a) = base x a ∨ f (base x a) = -base x a := by
  have im : f (base x a) ∈ Set.range (pts x) := by
    rw [← h.2]
    exact ⟨_,⟨(a,false),rfl⟩,rfl⟩
  obtain ⟨⟨l,c⟩,e⟩ := im
  have t := h.1 (base x a) 0
  rw [atZero h,sub_zero,sub_zero,← e,len_pts] at t
  have : l = a := s.separate t
  subst l
  cases c
  · exact Or.inl e.symm
  · exact Or.inr e.symm

lemma frameRigid (s : Shape x) (hy : x (0,true) = 0)
    (h : Sym (pts x) f) (h0 : f (base x 0) = base x 0) : f = id := by
  have h1 : f (base x 1) = base x 1 := by
    rcases samePair s h 1 with e|e
    · exact e
    · have t := h.1 (base x 0) (base x 1)
      rw [h0,e] at t
      simp [len2,base,hy] at t
      nlinarith [mul_pos s.pos s.posX]
  funext u
  have t := h.1 u 0
  have a := h.1 u (base x 0)
  have c := h.1 u (base x 1)
  rw [atZero h,sub_zero,sub_zero] at t
  rw [h0] at a
  rw [h1] at c
  simp [len2,base,hy] at a c t
  have k : (f u).1 = u.1 := by
    apply mul_left_cancel₀ s.pos.ne'
    linarith
  ext
  · exact k
  · change (f u).2 = u.2
    apply mul_left_cancel₀ s.posY.ne'
    rw [k] at c t
    linarith

theorem full (s : Shape x) (hy : x (0,true) = 0) (f : Plane → Plane) :
    Sym (pts x) f ↔ f = id ∨ f = Neg.neg := by
  constructor
  · intro h
    rcases samePair s h 0 with e|e
    · exact Or.inl (frameRigid s hy h e)
    · have h' : Sym (pts x) (Neg.neg ∘ f) := by
        constructor
        · intro u v
          rw [← h.1 u v]
          simp [len2]
          ring
        · rw [Set.image_comp,h.2,neg_range]
      have q := frameRigid s hy h' (by simp [e])
      right
      funext u
      exact neg_eq_iff_eq_neg.mp (congrFun q u)
  · rintro (rfl|rfl)
    · simp [Sym]
    · refine ⟨?_,neg_range x⟩
      intro u v
      simp [len2]
      ring

end
end Half
