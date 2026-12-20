import Cells

noncomputable section
namespace Cel
variable {I : Type} [LinearOrder I] [OrderTop I] {H : Heights I} {s q : Point I}
  {i j : I}

lemma identify (g : Good H s) (d : Good H q) (x : s.x = q.x) (y : s.y = q.y)
    (test : ∀ k, Regular H k s.x s.y ∨
      (s.a k = q.a k ∧ s.b k = q.b k ∧ s.w k = q.w k)) : s = q := by
  have same (k : I) : s.a k = q.a k ∧ s.b k = q.b k ∧ s.w k = q.w k := by
    rcases test k with h|h
    · have m := h.forced (g.valid k)
      rw [x,y] at h
      have n := h.forced (d.valid k)
      rw [m.1,m.2.1,m.2.2,x,y,n.1,n.2.1,n.2.2]
      exact ⟨rfl,rfl,rfl⟩
    exact h
  exact Point.ext x y (funext fun k => (same k).1)
    (funext fun k => (same k).2.1) (funext fun k => (same k).2.2)

lemma Good.none (g : Good H s) (off : ∀ k, ¬Active H s k) :
    s = base H := by
  have x := g.f.idle fun k => (not_active (off k)).1
  have y := g.g.idle fun k => (not_active (off k)).2
  exact identify g (base_good H) x y (fun k => .inl (by rw [x,y]; exact reg_zero H k))

lemma Good.one (g : Good H s) (ei : s.a i = s.b i + r (H.h i))
    (off : ∀ k, k ≠ i → ¬Active H s k) : ∃ t, s = solo H i t := by
  have ⟨y,x,f⟩ := g.single ei off
  have a := (g.a i).below (by rw [x]; exact (H.low i).trans_lt (H.mid i))
  have b := (g.b i).below (by rw [y]; exact H.cp i)
  rw [x] at a
  rw [y] at b
  have cost := congrArg Prod.fst f
  have phase := congrArg Prod.snd f
  rw [F_fst,a,r_fst,Prod.fst_zero] at cost
  simp [F,a] at phase
  let t : Mu 3 := ⟨(s.w i).2,phase⟩
  refine ⟨t,identify g (solo_good H i t) x y ?_⟩
  intro k
  by_cases e : k = i
  · subst k
    have ⟨a',b',w'⟩ := solo_data H i t
    right
    rw [a,b,a',b',w']
    exact ⟨rfl,rfl,Prod.ext (by dsimp; linarith) rfl⟩
  left
  rw [x,y]
  exact reg_one H e

lemma Good.two (g : Good H s) (ij : i < j) (ei : s.a i = s.b i + r (H.h i))
    (ej : s.a j = s.b j + r (H.h j)) (sm : ∀ k, ¬ Large H s k) :
    ∃ t u, s = duo H i j t u := by
  have ci : EqualCost H s i := congrArg Prod.fst ei
  have cj : EqualCost H s j := congrArg Prod.fst ej
  have ⟨ff,gi⟩ := g.pairForce ij ci cj fun k ki kj act =>
    g.pairOnly ij ci cj k ki kj (g.equal act (sm k))
  have ⟨y,x⟩ := g.pairPhases ij ei ej
  have ⟨a,b,c,d⟩ := duo_bounds H ij
  have ai := (g.a i).above (ne_top_of_lt ij) (by rwa [x])
  have bi := ((g.b i).below (by rwa [y])).trans y
  have aj := ((g.a j).below (by rwa [x])).trans x
  have bj := ((g.b j).below (by rwa [y])).trans y
  have pi := congrArg Prod.snd gi
  have pj := congrArg Prod.snd ff.symm
  simp [G,bi] at pi
  simp [F,ai,aj,pi] at pj
  have li := congrArg Prod.fst gi
  have lj := congrArg Prod.fst ff
  simp [bi] at li
  simp [ai,aj] at lj
  let t : Mu 3 := ⟨(s.w i).2,pi⟩
  let u : Mu 3 := ⟨(s.w j).2,pj⟩
  refine ⟨t,u,identify g (duo_good H ij t u) x y ?_⟩
  have ⟨ai',bi',aj',bj',wi,wj⟩ := duo_data H ij t u
  intro k
  by_cases e : k = i
  · subst k
    right; rw [ai,bi,ai',bi',wi]
    exact ⟨rfl,rfl,Prod.ext (by dsimp; linarith) rfl⟩
  by_cases e' : k = j
  · subst k
    right; rw [aj,bj,aj',bj',wj]
    exact ⟨rfl,rfl,Prod.ext (by dsimp; linarith) rfl⟩
  left
  rw [x,y]
  exact reg_pair H ij e e'

lemma Good.large (g : Good H s) (big : Large H s i) : ∃ t, s = node H i t := by
  have x : if i = ⊤ then H.C < s.x.1 else s.x = r (H.c i) := by
    split
    · subst i; rw [← (g.a ⊤).top]; exact big.1
    · exact (g.a i).large ‹_› big.1
  have y : if i = ⊤ then H.C < s.y.1 else s.y = r (H.c i) := by
    split
    · subst i; rw [← (g.b ⊤).top]; exact big.2
    · exact (g.b i).large ‹_› big.2
  have off (k : I) (ki : k ≠ i) : ¬Active H s k := by
    have h := reg_node H ki x y
    exact (h.make (h.forced (g.valid k))).2
  have fi := (g.f.one (i:=i) fun k l => (not_active (off k l)).1).pos (by
    split at x
    · exact (H.cp i).trans ((H.high i).trans_lt x)
    rw [x]; exact H.cp i)
  have gi := (g.g.one (i:=i) fun k l => (not_active (off k l)).2).pos (by
    split at y
    · exact (H.cp i).trans ((H.high i).trans_lt y)
    rw [y]; exact H.cp i)
  have la := congrArg Prod.fst fi
  have lb := congrArg Prod.fst gi
  rw [F_fst,Prod.fst_zero] at la
  rw [G_fst,Prod.fst_zero] at lb
  have w := (g.dist i).second (by rw [Prod.fst_add,r_fst]; linarith [H.pos i])
  have lw := congrArg Prod.fst w
  have pw := congrArg Prod.snd w
  have pa := congrArg Prod.snd fi
  have pb := congrArg Prod.snd gi
  simp at lw pw
  simp [F] at pa
  simp [G] at pb
  have eq : (s.b i).2 = -(s.w i).2 := by rw [pw,neg_neg]
  have tors : 2 • (s.w i).2 = 0 := by
    rw [eq,show 3 = 2+1 from rfl,add_smul,one_smul] at pb
    convert pb using 1
    abel
  let t : Mu 2 := ⟨(s.w i).2,tors⟩
  have a : s.a i = leftA H i t := by
    apply Prod.ext
    · simp only [leftA]; linarith
    change (s.a i).2 = -(s.w i).2
    rw [show 3 = 2+1 from rfl,add_smul,one_smul,tors,zero_add] at pa
    exact eq_neg_of_add_eq_zero_left pa
  have b : s.b i = leftB H i t :=
    Prod.ext (by simp only [leftB]; linarith) eq
  have x' : s.x = (node H i t).x := by
    split at x
    · subst i
      rw [← (g.a ⊤).top,a]; simp [node]
    simpa only [node,if_neg ‹i ≠ ⊤›] using x
  have y' : s.y = (node H i t).y := by
    split at y
    · subst i
      rw [← (g.b ⊤).top,b]; simp [node]
    simpa only [node,if_neg ‹i ≠ ⊤›] using y
  refine ⟨t,identify g (node_good H i t) x' y' ?_⟩
  intro k
  by_cases e : k = i
  · subst k
    have ⟨a',b',w'⟩ := node_data H i t
    right; rw [a,b,a',b',w']
    exact ⟨rfl,rfl,Prod.ext (by dsimp; linarith) rfl⟩
  exact .inl (reg_node H e x y)

lemma Good.complete (g : Good H s) : ∃ p, build H p = s := by
  by_cases big : ∃ i, Large H s i
  · obtain ⟨i,h⟩ := big
    obtain ⟨t,e⟩ := g.large h
    exact ⟨.inr (.inr (.inl (i,t))),e.symm⟩
  push Not at big
  by_cases a : ∃ i, Active H s i
  · obtain ⟨i,h⟩ := a
    have ei := g.active_eq h (big i)
    by_cases b : ∃ j, j ≠ i ∧ Active H s j
    · obtain ⟨j,n,l⟩ := b
      have ej := g.active_eq l (big j)
      rcases n.symm.lt_or_gt with ij|ji
      · obtain ⟨t,u,e⟩ := g.two ij ei ej big
        exact ⟨.inr (.inr (.inr (⟨(i,j),ij⟩,t,u))),e.symm⟩
      · obtain ⟨t,u,e⟩ := g.two ji ej ei big
        exact ⟨.inr (.inr (.inr (⟨(j,i),ji⟩,t,u))),e.symm⟩
    obtain ⟨t,e⟩ := g.one ei (fun k l h' => b ⟨k,l,h'⟩)
    exact ⟨.inr (.inl (i,t)),e.symm⟩
  exact ⟨.inl (), (g.none (fun k h => a ⟨k,h⟩)).symm⟩

end Cel
