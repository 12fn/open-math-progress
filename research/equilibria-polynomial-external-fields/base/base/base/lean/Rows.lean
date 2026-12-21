import Forces

noncomputable section
namespace Cel
variable {I : Type} [LinearOrder I] [OrderTop I]
variable {H : Heights I} {s : Point I} {i j k : I} {x y a b : D}

def pick (H : Heights I) (k : I) (x : D) :=
  if x.1 < H.c k then x else r (H.c k)

def freeW (H : Heights I) (k : I) (x y : D) :=
  if (pick H k x).1 < (pick H k y).1 + H.h k then -pick H k x
  else -(pick H k y + r (H.h k))

def Regular (H : Heights I) (k : I) (x y : D) : Prop :=
  (x.1 < H.c k ∨ (k ≠ ⊤ ∧ H.c k < x.1)) ∧
  (y.1 < H.c k ∨ (k ≠ ⊤ ∧ H.c k < y.1)) ∧
  (pick H k x).1 ≠ (pick H k y).1 + H.h k

def DefaultAt (H : Heights I) (s : Point I) (k : I) : Prop :=
  s.a k = pick H k s.x ∧ s.b k = pick H k s.y ∧ s.w k = freeW H k s.x s.y

structure ValidAt (H : Heights I) (s : Point I) (k : I) : Prop where
  a : link H k s.x (s.a k)
  b : link H k s.y (s.b k)
  d : tri 0 (s.a k+s.w k) (s.b k+r (H.h k)+s.w k)

lemma Good.valid (g : Good H s) (k : I) : ValidAt H s k := ⟨g.a k,g.b k,g.dist k⟩

lemma link.unique (l : link H k x a)
    (h : x.1 < H.c k ∨ (k ≠ ⊤ ∧ H.c k < x.1)) : a = pick H k x := by
  rcases h with h|⟨ne,h⟩
  · rw [pick, if_pos h]; exact l.below h
  · rw [pick, if_neg h.not_gt]; exact l.above ne h

lemma link.copy (h : x.1 < H.c k) : link H k x x := by
  unfold link
  split
  · rfl
  exact .inr (.inr ⟨rfl,h.le⟩)

lemma link.const (n : k ≠ ⊤) (h : H.c k < x.1) : link H k x (r (H.c k)) := by
  rw [link, if_neg n]
  exact .inr (.inl ⟨rfl,h.le⟩)

lemma link.pick (h : x.1 < H.c k ∨ (k ≠ ⊤ ∧ H.c k < x.1)) :
    link H k x (Cel.pick H k x) := by
  rcases h with h|⟨ne,h⟩
  · rw [Cel.pick, if_pos h]; exact link.copy h
  · rw [Cel.pick, if_neg h.not_gt]; exact link.const ne h

omit [OrderTop I] in
lemma pick_le (H : Heights I) (k : I) (x : D) : (pick H k x).1 ≤ H.C := by
  unfold pick
  split
  · exact le_trans (by apply le_of_lt; assumption) (H.high k)
  exact H.high k

lemma Regular.forced (h : Regular H k s.x s.y) (v : ValidAt H s k) :
    DefaultAt H s k := by
  have ea := v.a.unique h.1
  have eb := v.b.unique h.2.1
  refine ⟨ea,eb,?_⟩
  have d := v.d
  rw [ea,eb] at d
  unfold freeW
  rcases h.2.2.lt_or_gt with l|l
  · rw [if_pos l]; exact d.first l
  · rw [if_neg l.not_gt]; exact d.second l

lemma Regular.make (h : Regular H k s.x s.y) (e : DefaultAt H s k) :
    ValidAt H s k ∧ ¬Active H s k := by
  have eq : ¬EqualCost H s k := by
    unfold EqualCost
    rw [e.1,e.2.1]
    exact h.2.2
  have d : tri 0 (s.a k+s.w k) (s.b k+r (H.h k)+s.w k) := by
    rw [e.1,e.2.1,e.2.2,freeW]
    split
    · left
      constructor
      · rw [add_neg_cancel]
      simp only [Prod.fst_zero, Prod.fst_add, r_fst, Prod.fst_neg]
      linarith
    · right; left
      constructor
      · rw [add_neg_cancel]
      simp only [Prod.fst_zero, Prod.fst_add, r_fst, Prod.fst_neg]
      linarith
  have v : ValidAt H s k := ⟨by rw [e.1]; exact link.pick h.1,
    by rw [e.2.1]; exact link.pick h.2.1,d⟩
  refine ⟨v,fun act => eq ?_⟩
  have sm : ¬Large H s k := by
    intro l
    have ll := l.1
    rw [e.1] at ll
    exact ll.not_ge (pick_le H k _)
  exact congrArg Prod.fst (active_eq_of_dist v.d act sm)

lemma reg_zero (H : Heights I) (k : I) : Regular H k 0 0 := by
  have h : (0:D).1 < H.c k := H.cp k
  refine ⟨.inl h,.inl h,?_⟩
  rw [pick,if_pos h]; simp [ne_of_lt (H.pos k)]

lemma reg_one (H : Heights I) (ki : k ≠ i) : Regular H k (r (H.h i)) 0 := by
  have h : (0:D).1 < H.c k := H.cp k
  have l : (r (H.h i)).1 < H.c k := (H.low i).trans_lt (H.mid k)
  refine ⟨.inl l,.inl h,?_⟩
  rw [pick,pick,if_pos l,if_pos h,r_fst,Prod.fst_zero,zero_add]
  exact H.mono.injective.ne ki.symm

lemma reg_node (H : Heights I) (ki : k ≠ i)
    (hx : if i = ⊤ then H.C < x.1 else x = r (H.c i))
    (hy : if i = ⊤ then H.C < y.1 else y = r (H.c i)) :
    Regular H k x y := by
  by_cases p : i = ⊤
  · rw [if_pos p] at hx hy
    have a' := (H.high k).trans_lt hx
    have b' := (H.high k).trans_lt hy
    have n := ki.trans_eq p
    refine ⟨.inr ⟨n,a'⟩,.inr ⟨n,b'⟩,?_⟩
    rw [pick,pick,if_neg a'.not_gt,if_neg b'.not_gt]
    linarith [H.pos k]
  rw [if_neg p] at hx hy
  rw [hx,hy]
  have t : (r (H.c i)).1 < H.c k ∨ (k ≠ ⊤ ∧ H.c k < (r (H.c i)).1) := by
    rcases ki.lt_or_gt with l|l
    · exact .inr ⟨ne_top_of_lt l,H.lt l⟩
    · exact .inl (H.lt l)
  exact ⟨t,t,by linarith [H.pos k]⟩

lemma reg_pair (H : Heights I) (ij : i < j) (ki : k ≠ i) (kj : k ≠ j) :
    Regular H k (r (H.c i - H.h i + H.h j)) (r (H.c i - H.h i)) := by
  rcases ki.lt_or_gt with l|l
  · have a' : H.c k < (r (H.c i - H.h i + H.h j)).1 := by
      rw [r_fst]; linarith [H.lt l,H.mono ij]
    have b' : H.c k < (r (H.c i - H.h i)).1 := by
      rw [r_fst]; linarith [H.sep l,H.low i]
    exact ⟨.inr ⟨ne_top_of_lt l,a'⟩,.inr ⟨ne_top_of_lt l,b'⟩,by
      rw [pick,pick,if_neg a'.not_gt,if_neg b'.not_gt]; linarith [H.pos k]⟩
  · have a' : (r (H.c i - H.h i + H.h j)).1 < H.c k := by
      rw [r_fst]; linarith [H.sep l,H.low j,H.pos i]
    have b' : (r (H.c i - H.h i)).1 < H.c k := by
      rw [r_fst]; linarith [H.lt l,H.pos i]
    refine ⟨.inl a',.inl b',?_⟩
    rw [pick,pick,if_pos a',if_pos b',r_fst,r_fst]
    intro h
    exact kj (H.mono.injective (by linarith))

end Cel
