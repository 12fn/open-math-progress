import Rule

noncomputable section
namespace Cel
variable {I : Type}
def three (a b c : D) : Fin 3 → D := ![a,b,c]
abbrev Menu (I : Type) := Option (Option I)
def menu (x : D) (f : I → D) : Menu I → D
  | none => 0
  | some none => x
  | some (some i) => f i

lemma tie_tri {a b c : D} (h : Tie (three a b c)) : tri a b c := by
  obtain ⟨i,j,n,e,l⟩ := h
  have l0 := l 0
  have l1 := l 1
  have l2 := l 2
  fin_cases i <;> fin_cases j
  · exact False.elim (n rfl)
  · exact .inl ⟨e,l2⟩
  · exact .inr (.inl ⟨e,l1⟩)
  · exact .inl ⟨e.symm,le_trans (le_of_eq (congrArg Prod.fst e.symm)) l2⟩
  · exact False.elim (n rfl)
  · exact .inr (.inr ⟨e,l0⟩)
  · exact .inr (.inl ⟨e.symm,le_trans (le_of_eq (congrArg Prod.fst e.symm)) l1⟩)
  · exact .inr (.inr ⟨e.symm,le_trans (le_of_eq (congrArg Prod.fst e.symm)) l0⟩)
  · exact False.elim (n rfl)

lemma sharp_tri {a b c : D} (h : tri a b c)
    (no : ¬(a.1 = b.1 ∧ a.1 = c.1)) : Sharp (three a b c) := by
  rcases h with ⟨e,l⟩|⟨e,l⟩|⟨e,l⟩
  · subst b
    refine ⟨0,1,by decide,rfl,?_⟩
    intro k
    fin_cases k <;> simp [three]
    exact l.lt_of_ne fun t => no ⟨rfl,t⟩
  · subst c
    refine ⟨0,2,by decide,rfl,?_⟩
    intro k
    fin_cases k <;> simp [three]
    exact l.lt_of_ne fun t => no ⟨t,rfl⟩
  · subst c
    refine ⟨1,2,by decide,rfl,?_⟩
    intro k
    fin_cases k <;> simp [three]
    exact l.lt_of_ne fun t => no ⟨t.symm,t.symm⟩

lemma tie_many {x : D} {f : I → D} (h : Tie (menu x f)) : many x f := by
  obtain ⟨a,b,ne,e,l⟩ := h
  have lx := l (some none)
  have l0 := l none
  have lf (i) := l (some (some i))
  rcases a with _|(_|i) <;> rcases b with _|(_|j) <;>
    simp only [menu] at e lx l0 lf
  · contradiction
  · exact .inl ⟨e.symm,lf⟩
  · exact .inr (.inl ⟨j,e.symm,lx,lf⟩)
  · rw [e] at lf; exact .inl ⟨e,lf⟩
  · contradiction
  · exact .inr (.inr (.inl ⟨j,e.symm,l0,lf⟩))
  · rw [e] at lx lf; exact .inr (.inl ⟨i,e,lx,lf⟩)
  · rw [e] at l0 lf; exact .inr (.inr (.inl ⟨i,e,l0,lf⟩))
  · exact .inr (.inr (.inr ⟨i,j,fun p => ne (by rw [p]),e,l0,lx,lf⟩))

lemma menu_base {x : D} {f : I → D} (m : many x f) (off : ∀ k, 0 < (f k).1) :
    Sharp (menu x f) := by
  refine ⟨none,some none,by simp,(m.idle off).symm,?_⟩
  rintro (_|(_|k)) <;> simp [menu]
  exact off k

lemma menu_one {x : D} {f : I → D} (m : many x f) (i : I)
    (xp : 0 < x.1) (off : ∀ k, k ≠ i → 0 < (f k).1) : Sharp (menu x f) := by
  refine ⟨none,some (some i),by simp,((m.one off).pos xp).symm,?_⟩
  rintro (_|(_|k)) <;> simp [menu]
  · exact xp
  exact off k

variable [LinearOrder I] [OrderTop I] {H : Heights I} {s : Point I} {k i j : I}
def StrictAt (H : Heights I) (s : Point I) (k : I) : Prop :=
  (k ≠ ⊤ → Sharp (three (r (H.c k)) s.x (s.a k)) ∧
    Sharp (three (r (H.c k)) s.y (s.b k))) ∧
  Sharp (three 0 (s.a k+s.w k) (s.b k+r (H.h k)+s.w k))

def Strict (H : Heights I) (s : Point I) : Prop :=
  (∀ k, StrictAt H s k) ∧ Sharp (menu s.x (F H s)) ∧ Sharp (menu s.y (G H s))

lemma Good.strictAt (g : Good H s)
    (a : H.c k = s.x.1 → H.c k ≠ (s.a k).1)
    (b : H.c k = s.y.1 → H.c k ≠ (s.b k).1)
    (d : EqualCost H s k → (s.a k).1 + (s.w k).1 ≠ 0) : StrictAt H s k := by
  constructor
  · intro n
    have x := g.a k
    have y := g.b k
    rw [link,if_neg n] at x y
    exact ⟨sharp_tri x (fun h => a h.1 h.2),sharp_tri y (fun h => b h.1 h.2)⟩
  apply sharp_tri (g.dist k)
  rintro ⟨h,l⟩
  simp only [Prod.fst_zero,Prod.fst_add,r_fst] at h l
  exact d (by unfold EqualCost; linarith) h.symm

lemma Regular.strict (reg : Regular H k s.x s.y) (g : Good H s) :
    StrictAt H s k ∧ ¬Active H s k := by
  have m := reg.forced (g.valid k)
  refine ⟨g.strictAt ?_ ?_ ?_, (reg.make m).2⟩
  · intro e; rcases reg.1 with h|⟨_,h⟩ <;> linarith
  · intro e; rcases reg.2.1 with h|⟨_,h⟩ <;> linarith
  intro h
  unfold EqualCost at h
  rw [m.1,m.2.1] at h
  exact False.elim (reg.2.2 h)

lemma strict_base (H : Heights I) : Strict H (base H) := by
  have g := base_good H
  have h (k) := (reg_zero H k).strict (s:=base H) g
  exact ⟨fun k => (h k).1,menu_base g.f (fun k => (not_active (h k).2).1),
    menu_base g.g (fun k => (not_active (h k).2).2)⟩

lemma strict_solo (H : Heights I) (i : I) (t : Mu 3) : Strict H (solo H i t) := by
  have g := solo_good H i t
  have h (k) (ki : k ≠ i) := (reg_one H ki).strict (s:=solo H i t) g
  have ⟨a,b,w⟩ := solo_data H i t
  refine ⟨fun k => ?_,menu_one g.f i (H.pos i) (fun k ki => (not_active (h k ki).2).1),
    menu_base g.g (fun k => ?_)⟩
  · by_cases e : k = i
    · subst k
      apply g.strictAt
      · intro p; rw [a,r_fst]; exact ((H.low i).trans_lt (H.mid i)).ne'
      · intro p; rw [b]; exact (H.cp i).ne'
      intro _; rw [w,a,r_fst]
      dsimp; linarith [H.big,H.low i,H.high i,H.cp i,H.pos i]
    exact (h k e).1
  by_cases e : k = i
  · subst k; rw [G_fst,b,w,Prod.fst_zero]
    dsimp; linarith [H.pos i]
  exact (not_active (h k e).2).2

lemma strict_node (H : Heights I) (i : I) (t : Mu 2) : Strict H (node H i t) := by
  have g := node_good H i t
  have ⟨x,y⟩ := node_xy H i t
  have h (k) (ki : k ≠ i) := (reg_node H ki x y).strict g
  have ⟨a,b,w⟩ := node_data H i t
  have ⟨ha,hb⟩ := node_high H i t
  refine ⟨fun k => ?_,menu_one g.f i ?_ (fun k ki => (not_active (h k ki).2).1),
    menu_one g.g i ?_ (fun k ki => (not_active (h k ki).2).2)⟩
  · by_cases e : k = i
    · subst k
      apply g.strictAt
      · intro _; rw [a]; exact ((H.high i).trans_lt ha).ne
      · intro _; rw [b]; exact ((H.high i).trans_lt hb).ne
      intro _; rw [w,a]
      simp only [leftA]; linarith [H.pos i]
    exact (h k e).1
  · split at x
    · exact (H.cp i).trans ((H.high i).trans_lt x)
    rw [x]; exact H.cp i
  split at y
  · exact (H.cp i).trans ((H.high i).trans_lt y)
  rw [y]; exact H.cp i

lemma strict_duo (H : Heights I) (ij : i < j) (t u : Mu 3) : Strict H (duo H i j t u) := by
  let s := duo H i j t u
  have g : Good H s := duo_good H ij t u
  have h (k) (ki : k ≠ i) (kj : k ≠ j) := (reg_pair H ij ki kj).strict (s:=s) g
  have ⟨ai,bi,aj,bj,wi,wj⟩ := duo_data H ij t u
  have ⟨a,b,c,d⟩ := duo_bounds H ij
  have xp : 0 < s.x.1 := (H.cp i).trans a
  have yp : 0 < s.y.1 := diff_pos H i
  have neg : (F H s i).1 < 0 := by
    simp only [s,F_fst,ai,wi,r_fst]; linarith [H.pos i]
  have pos : 0 < (G H s j).1 := by
    simp only [s,G_fst,bj,wj,r_fst]; linarith [H.mono ij]
  have gf := g.f.two (i:=i) (j:=j) xp fun k ki kj => (not_active (h k ki kj).2).1
  refine ⟨fun k => ?_,?_,menu_one g.g i yp (fun k ki => ?_)⟩
  · by_cases e : k = i
    · subst k
      apply g.strictAt
      · exact fun p => False.elim (a.ne p)
      · exact fun p => False.elim (c.ne' p)
      intro _; simp only [s,ai,wi,r_fst]
      linarith [H.big,H.low i,H.high i,H.pos i]
    by_cases f : k = j
    · subst k
      apply g.strictAt
      · exact fun p => False.elim (b.ne' p)
      · exact fun p => False.elim (d.ne' p)
      intro _; simp only [s,aj,wj,r_fst]
      linarith [H.big,H.low j,H.high i,H.pos i,H.pos j]
    exact (h k e f).1
  · refine ⟨some (some i),some (some j),by simp [ij.ne],gf.neg neg,?_⟩
    rintro (_|(_|k)) <;> simp only [menu,ne_eq,Option.some.injEq] <;> intro ki kj
    · exact neg
    · exact neg.trans xp
    exact neg.trans (not_active (h k ki kj).2).1
  by_cases e : k = j
  · subst k; exact pos
  exact (not_active (h k ki e).2).2

lemma Good.strict (g : Good H s) : Strict H s := by
  obtain ⟨p,rfl⟩ := g.complete
  rcases p with _|⟨i,t⟩|⟨i,t⟩|⟨⟨⟨i,j⟩,ij⟩,t,u⟩
  · exact strict_base H
  · exact strict_solo H i t
  · exact strict_node H i t
  · exact strict_duo H ij t u

end Cel
