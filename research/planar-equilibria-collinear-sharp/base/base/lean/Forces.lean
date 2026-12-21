import Basic
noncomputable section
namespace Cel
variable {I : Type} {i j : I} {x : D} {f : I → D}

lemma many.idle (e : many x f) (h : ∀ k, 0 < (f k).1) : x = 0 := by
  rcases e with ⟨e,_⟩|⟨i,e,_⟩|⟨i,e,l,_⟩|⟨i,_,_,_,l,_⟩
  · exact e
  · have p := h i
    rw [e, Prod.fst_zero] at p
    exact False.elim (lt_irrefl _ p)
  · rw [← e] at l
    exact False.elim ((h i).not_ge l)
  · exact False.elim ((h i).not_ge l)

lemma many.one (e : many x f) (h : ∀ k, k ≠ i → 0 < (f k).1) :
    tri 0 x (f i) := by
  have only : ∀ k, (f k).1 ≤ 0 → k = i := by
    intro k l
    by_contra hk
    exact (h k hk).not_ge l
  rcases e with ⟨e,l⟩|⟨k,e,l,_⟩|⟨k,e,l,_⟩|⟨k,m,ne,e,l,_⟩
  · exact .inl ⟨e.symm, l i⟩
  · rw [← only k (by rw [e]; exact le_rfl)]
    exact .inr (.inl ⟨e.symm,l⟩)
  · rw [← only k (by rwa [e])]
    exact .inr (.inr ⟨e.symm,l⟩)
  · exact False.elim (ne ((only k l).trans (only m (e ▸ l : (f m).1 ≤ 0)).symm))

lemma many.two (e : many x f) (pos : 0 < x.1)
    (h : ∀ k, k ≠ i → k ≠ j → 0 < (f k).1) : tri 0 (f i) (f j) := by
  have only : ∀ k, (f k).1 ≤ 0 → k = i ∨ k = j := by
    intro k l
    by_contra! hk
    exact (h k hk.1 hk.2).not_ge l
  rcases e with ⟨e,_⟩|⟨k,e,_,l⟩|⟨k,_,l,_⟩|⟨k,m,ne,e,l,_⟩
  · rw [e] at pos
    exact False.elim (lt_irrefl _ pos)
  · rcases only k (by rw [e]; exact le_rfl) with rfl|rfl
    · exact .inl ⟨e.symm,l j⟩
    · exact .inr (.inl ⟨e.symm,l i⟩)
  · exact False.elim (pos.not_ge l)
  · rcases only k l with rfl|rfl <;>
      rcases only m (e ▸ l : (f m).1 ≤ 0) with rfl|rfl
    · exact False.elim (ne rfl)
    · exact .inr (.inr ⟨e,l⟩)
    · exact .inr (.inr ⟨e.symm,by rwa [← e]⟩)
    · exact False.elim (ne rfl)

lemma tri.pos {a b : D} (e : tri 0 a b) (p : 0 < a.1) : b = 0 := by
  rcases e with ⟨e,_⟩|⟨e,_⟩|⟨_,l⟩
  · rw [← e] at p
    exact False.elim (lt_irrefl _ p)
  · exact e.symm
  · exact False.elim (p.not_ge l)

lemma tri.revPos {a b : D} (e : tri 0 a b) (p : 0 < b.1) : a = 0 := by
  rcases e with ⟨e,_⟩|⟨e,_⟩|⟨e,l⟩
  · exact e.symm
  · rw [← e] at p
    exact False.elim (lt_irrefl _ p)
  · rw [e] at l
    exact False.elim (p.not_ge l)

lemma tri.neg {a b : D} (e : tri 0 a b) (p : a.1 < 0) : a = b := by
  rcases e with ⟨e,_⟩|⟨_,l⟩|⟨e,_⟩
  · rw [← e] at p
    exact False.elim (lt_irrefl _ p)
  · exact False.elim (p.not_ge l)
  · exact e

lemma tri.bound {a b : D} (e : tri 0 a b) : min 0 a.1 ≤ b.1 := by
  rcases e with ⟨_,l⟩|⟨e,_⟩|⟨e,_⟩
  · exact (min_le_left _ _).trans l
  · rw [← e]; exact min_le_left _ _
  · rw [← e]; exact min_le_right _ _

lemma tri.first {a b w : D} (e : tri 0 (a+w) (b+w)) (p : a.1 < b.1) :
    w = -a := by
  rcases e with ⟨e,_⟩|⟨e,l⟩|⟨e,_⟩
  · exact eq_neg_of_add_eq_zero_right e.symm
  · have q := congrArg Prod.fst e
    simp only [Prod.fst_add,Prod.fst_zero] at q l
    linarith
  · rw [add_right_cancel e] at p
    exact False.elim (lt_irrefl _ p)

lemma tri.second {a b w : D} (e : tri 0 (a+w) (b+w)) (p : b.1 < a.1) :
    w = -b := by
  rcases e with ⟨e,l⟩|⟨e,_⟩|⟨e,_⟩
  · have q := congrArg Prod.fst e
    simp only [Prod.fst_add,Prod.fst_zero] at q l
    linarith
  · exact eq_neg_of_add_eq_zero_right e.symm
  · rw [add_right_cancel e] at p
    exact False.elim (lt_irrefl _ p)

variable [LinearOrder I] [OrderTop I] {H : Heights I} {s : Point I}

omit [OrderTop I] in
lemma not_active (p : ¬ Active H s i) : 0 < (F H s i).1 ∧ 0 < (G H s i).1 := by
  simpa [Active] using p

lemma Good.single (g : Good H s) (ei : s.a i = s.b i + r (H.h i))
    (off : ∀ k, k ≠ i → ¬Active H s k) :
    s.y = 0 ∧ s.x = r (H.h i) ∧ F H s i = 0 := by
  have f := g.f.one (i:=i) fun k l => (not_active (off k l)).1
  have t := g.g.one (i:=i) fun k l => (not_active (off k l)).2
  have diff : (F H s i).1 + H.h i = (G H s i).1 := by simp [ei]; ring
  have ec : (s.a i).1 = (s.b i).1 + H.h i := congrArg Prod.fst ei
  have yp : 0 ≤ s.y.1 := by
    by_contra! yn
    have gy := congrArg Prod.fst (t.neg yn)
    have by' := (g.b i).below (yn.trans (H.cp i))
    rw [by'] at ec
    have xl : s.y.1 < s.x.1 := by
      by_contra! l
      rw [(g.a i).below (l.trans_lt (yn.trans (H.cp i)))] at ec
      linarith [H.pos i]
    have le := f.bound
    exact (lt_min yn xl).not_ge (by linarith [H.pos i])
  have xp : 0 < s.x.1 := by
    by_contra! l
    rw [(g.a i).below (l.trans_lt (H.cp i))] at ec
    have := (le_min yp (H.cp i).le).trans (g.b i).bound
    linarith [H.pos i]
  have fi := f.pos xp
  have y := t.revPos (by rw [fi, Prod.fst_zero] at diff; linarith [H.pos i])
  have bi : s.b i = 0 := ((g.b i).below (by rw [y]; exact H.cp i)).trans y
  rw [bi,zero_add] at ei
  have xi : s.x.1 < H.c i := by
    by_contra! h
    have le := (g.a i).bound
    rw [min_eq_right h, ei,r_fst] at le
    linarith [H.low i,H.mid i]
  exact ⟨y, ((g.a i).below xi).symm.trans ei, fi⟩

lemma Good.pairPhases (g : Good H s) (ij : i < j)
    (ei : s.a i = s.b i + r (H.h i)) (ej : s.a j = s.b j + r (H.h j)) :
    s.y = r (H.c i - H.h i) ∧ s.x = r (H.c i - H.h i + H.h j) := by
  have ⟨y,x'⟩ := g.pair ij (congrArg Prod.fst ei) (congrArg Prod.fst ej)
  rw [(g.b i).below (by linarith [H.pos i]),
      (g.a i).above (ne_top_of_lt ij) (by linarith [H.mono ij])] at ei
  have sy : s.y = r (H.c i - H.h i) := by
    rw [eq_sub_of_add_eq ei.symm]
    ext <;> simp
  rw [(g.a j).below (by linarith [H.sep ij,H.low j,H.pos i]),
      (g.b j).below (by linarith [H.lt ij,H.pos i]), sy] at ej
  exact ⟨sy,by rw [ej]; ext <;> simp⟩

lemma Good.pairOnly (g : Good H s) (ij : i < j)
    (ei : EqualCost H s i) (ej : EqualCost H s j) (k : I) (ki : k ≠ i) (kj : k ≠ j) :
    ¬ EqualCost H s k := by
  intro ek
  have ⟨y,x'⟩ := g.pair ij ei ej
  rcases ki.lt_or_gt with l|l
  · have ⟨y',x''⟩ := g.pair l ek ei
    linarith [H.mono ij]
  · have ⟨_,x''⟩ := g.pair l ei ek
    exact kj (H.mono.injective (by linarith))

lemma Good.pairForce (g : Good H s) (ij : i < j)
    (ei : EqualCost H s i) (ej : EqualCost H s j)
    (off : ∀ k, k ≠ i → k ≠ j → ¬Active H s k) :
    F H s i = F H s j ∧ G H s i = 0 := by
  have ⟨y,x'⟩ := g.pair ij ei ej
  have f := g.f.two (i:=i) (j:=j) (by linarith [H.mono ij,H.mid i,H.low i,H.pos i])
    fun k l m => (not_active (off k l m)).1
  have t := g.g.two (i:=i) (j:=j) (by linarith [H.low i,H.mid i])
    fun k l m => (not_active (off k l m)).2
  unfold EqualCost at ei ej
  have di : (F H s i).1 + H.h i = (G H s i).1 := by simp [ei]; ring
  have dj : (F H s j).1 + H.h j = (G H s j).1 := by simp [ej]; ring
  have ff : F H s i = F H s j := by
    by_contra h
    have pos : 0 ≤ (F H s i).1 ∧ 0 ≤ (F H s j).1 := by
      rcases f with ⟨e,l⟩|⟨e,l⟩|⟨e,_⟩
      · rw [← e]; exact ⟨le_rfl,l⟩
      · rw [← e]; exact ⟨l,le_rfl⟩
      · contradiction
    have q := congrArg Prod.fst (t.pos (by linarith [H.pos i]))
    rw [Prod.fst_zero] at q
    linarith [H.pos j]
  refine ⟨ff, ?_⟩
  rw [ff] at di
  rcases t with ⟨e,_⟩|⟨e,l⟩|⟨e,_⟩
  · exact e.symm
  · have q := congrArg Prod.fst e
    rw [Prod.fst_zero] at q l
    linarith [H.mono ij]
  · have q := congrArg Prod.fst e
    linarith [H.mono ij]

end Cel
