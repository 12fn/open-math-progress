import Rows
noncomputable section
namespace Cel

abbrev Mu (n : ℕ) := {z : Circle1 // n • z = 0}
abbrev Pairs (I : Type) [LinearOrder I] := {p : I × I // p.1 < p.2}
abbrev Label (I : Type) [LinearOrder I] :=
  Unit ⊕ (I × Mu 3) ⊕ (I × Mu 2) ⊕ (Pairs I × Mu 3 × Mu 3)

variable {I : Type} [LinearOrder I] [OrderTop I]

def base (H : Heights I) : Point I :=
  ⟨0,0,fun k => pick H k 0,fun k => pick H k 0,fun k => freeW H k 0 0⟩

def solo (H : Heights I) (i : I) (t : Mu 3) : Point I :=
  let x := r (H.h i)
  ⟨x,0,fun k => pick H k x,fun k => pick H k 0,
    fun k => if k = i then (-(H.T+H.h i)/3,t.val) else freeW H k x 0⟩

def leftA (H : Heights I) (i : I) (t : Mu 2) : D := ((H.T+3*H.h i)/2,-t.val)
def leftB (H : Heights I) (i : I) (t : Mu 2) : D := ((H.T-H.h i)/2,-t.val)

def node (H : Heights I) (i : I) (t : Mu 2) : Point I :=
  let a := leftA H i t
  let b := leftB H i t
  let x := if i = ⊤ then a else r (H.c i)
  let y := if i = ⊤ then b else r (H.c i)
  ⟨x,y,fun k => if k = i then a else pick H k x,
   fun k => if k = i then b else pick H k y,
   fun k => if k = i then (-(H.T+H.h i)/2,t.val) else freeW H k x y⟩

def duo (H : Heights I) (i j : I) (t u : Mu 3) : Point I :=
  let x := r (H.c i-H.h i+H.h j)
  let y := r (H.c i-H.h i)
  ⟨x,y,fun k => pick H k x,fun k => pick H k y,
   fun k => if k = i then (-(H.T+H.h i+H.c i)/3,t.val) else
     if k = j then (-(H.T+H.h j+H.c i)/3,u.val) else freeW H k x y⟩

def build (H : Heights I) : Label I → Point I
  | .inl _ => base H
  | .inr (.inl (i,t)) => solo H i t
  | .inr (.inr (.inl (i,t))) => node H i t
  | .inr (.inr (.inr (p,t,u))) => duo H p.val.1 p.val.2 t u

variable {H : Heights I} {s : Point I} {i j k : I}
lemma assemble (v : ∀ k, ValidAt H s k) (f : many s.x (F H s)) (g : many s.y (G H s)) :
    Good H s := ⟨fun k => (v k).a, fun k => (v k).b, fun k => (v k).d, f, g⟩

lemma base_good (H : Heights I) : Good H (base H) := by
  have off (k : I) := (reg_zero H k).make (s:=base H) ⟨rfl,rfl,rfl⟩
  exact assemble (fun k => (off k).1)
    (.inl ⟨rfl,fun k => (not_active (off k).2).1.le⟩)
    (.inl ⟨rfl,fun k => (not_active (off k).2).2.le⟩)

omit [OrderTop I] in
lemma solo_data (H : Heights I) (i : I) (t : Mu 3) :
    (solo H i t).a i = r (H.h i) ∧ (solo H i t).b i = 0 ∧
    (solo H i t).w i = (-(H.T+H.h i)/3,t.val) := by
  have h : (0:D).1 < H.c i := H.cp i
  have l : (r (H.h i)).1 < H.c i := (H.low i).trans_lt (H.mid i)
  simp only [solo,pick,if_pos h,if_pos l,if_true,and_self]

lemma solo_good (H : Heights I) (i : I) (t : Mu 3) : Good H (solo H i t) := by
  let s := solo H i t
  have ⟨a,b,w⟩ := solo_data H i t
  have off (k : I) (ki : k ≠ i) := (reg_one H ki).make (s:=s)
    ⟨rfl,rfl,by simp [s,solo,ki]⟩
  have fi : F H s i = 0 := by
    unfold F
    rw [show s = _ from (rfl : s = solo H i t),a,w]
    ext <;> simp [t.property]; ring
  have gi : 0 ≤ (G H s i).1 := by
    rw [G_fst,show s = _ from (rfl : s = solo H i t),b,w,Prod.fst_zero]
    dsimp
    linarith [H.pos i]
  apply assemble
  · intro k
    by_cases e : k = i
    · subst k
      constructor
      · rw [a]; exact link.copy ((H.low i).trans_lt (H.mid i))
      · rw [b]; exact link.copy (H.cp i)
      rw [a,b,w,zero_add]
      right; right
      refine ⟨rfl,?_⟩
      simp only [Prod.fst_add,r_fst,Prod.fst_zero]
      linarith [H.big,H.low i,H.mid i,H.high i,H.pos i]
    exact (off k e).1
  · right; left
    refine ⟨i,fi,(H.pos i).le,fun k => ?_⟩
    by_cases e : k = i
    · subst k; rw [fi]; exact le_rfl
    exact (not_active (off k e).2).1.le
  · left
    refine ⟨rfl,fun k => ?_⟩
    by_cases e : k = i
    · subst k; exact gi
    exact (not_active (off k e).2).2.le

lemma node_data (H : Heights I) (i : I) (t : Mu 2) :
    (node H i t).a i = leftA H i t ∧ (node H i t).b i = leftB H i t ∧
    (node H i t).w i = (-(H.T+H.h i)/2,t.val) := by simp [node]

omit [OrderTop I] in
lemma node_high (H : Heights I) (i : I) (t : Mu 2) :
    H.C < (leftA H i t).1 ∧ H.C < (leftB H i t).1 := by
  simp only [leftA,leftB]
  constructor <;> linarith [H.big,H.low i,H.pos i]

lemma node_xy (H : Heights I) (i : I) (t : Mu 2) :
    (if i = ⊤ then H.C < (node H i t).x.1 else (node H i t).x = r (H.c i)) ∧
    (if i = ⊤ then H.C < (node H i t).y.1 else (node H i t).y = r (H.c i)) := by
  by_cases p : i = ⊤
  · simp only [node,if_pos p]; exact node_high H i t
  simp [node,p]

lemma node_good (H : Heights I) (i : I) (t : Mu 2) : Good H (node H i t) := by
  have ⟨a,b,w⟩ := node_data H i t
  have ⟨x,y⟩ := node_xy H i t
  have off (k : I) (ki : k ≠ i) := (reg_node H ki x y).make (s:=node H i t)
    (by simp [DefaultAt,node,ki])
  have ht : -t.val + 3 • t.val = 0 := by
    rw [show 3 = 2 + 1 from rfl, add_smul,one_smul,t.property]; abel
  have fi : F H (node H i t) i = 0 := by
    rw [F,a,w]
    ext <;> simp [leftA,ht]; ring
  have gi : G H (node H i t) i = 0 := by
    rw [G,b,w]
    ext <;> simp [leftB,ht]; ring
  have ⟨ha,hb⟩ := node_high H i t
  have cl := (H.high i).trans_lt ha
  have dl := (H.high i).trans_lt hb
  apply assemble
  · intro k
    by_cases e : k = i
    · subst k
      constructor
      · rw [a,link]; split
        · simp only [node, if_pos ‹i = ⊤›]
        · rw [if_neg ‹i ≠ ⊤›] at x; exact .inl ⟨x.symm,cl.le⟩
      · rw [b,link]; split
        · simp only [node, if_pos ‹i = ⊤›]
        · rw [if_neg ‹i ≠ ⊤›] at y; exact .inl ⟨y.symm,dl.le⟩
      rw [a,b,w]
      right; left
      constructor
      · ext <;> simp [leftB]; ring
      simp only [Prod.fst_zero,Prod.fst_add,leftA]
      linarith [H.pos i]
    exact (off k e).1
  · right; left
    refine ⟨i,fi,?_,fun k => ?_⟩
    · split at x
      · exact ((H.cp i).trans ((H.high i).trans_lt x)).le
      rw [x]; exact (H.cp i).le
    by_cases e : k = i
    · subst k; rw [fi]; exact le_rfl
    exact (not_active (off k e).2).1.le
  · right; left
    refine ⟨i,gi,?_,fun k => ?_⟩
    · split at y
      · exact ((H.cp i).trans ((H.high i).trans_lt y)).le
      rw [y]; exact (H.cp i).le
    by_cases e : k = i
    · subst k; rw [gi]; exact le_rfl
    exact (not_active (off k e).2).2.le

omit [OrderTop I] in
lemma duo_bounds (H : Heights I) (ij : i < j) :
    H.c i < (r (H.c i-H.h i+H.h j)).1 ∧ (r (H.c i-H.h i+H.h j)).1 < H.c j ∧
    (r (H.c i-H.h i)).1 < H.c i ∧ (r (H.c i-H.h i)).1 < H.c j := by
  simp only [r_fst]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [H.mono ij,H.pos i,H.sep ij,H.low j]

omit [OrderTop I] in
lemma duo_data (H : Heights I) (ij : i < j) (t u : Mu 3) :
    (duo H i j t u).a i = r (H.c i) ∧ (duo H i j t u).b i = r (H.c i-H.h i) ∧
    (duo H i j t u).a j = r (H.c i-H.h i+H.h j) ∧
    (duo H i j t u).b j = r (H.c i-H.h i) ∧
    (duo H i j t u).w i = (-(H.T+H.h i+H.c i)/3,t.val) ∧
    (duo H i j t u).w j = (-(H.T+H.h j+H.c i)/3,u.val) := by
  have ⟨a,b,c,d⟩ := duo_bounds H ij
  simp only [duo,pick,if_neg a.not_gt,if_pos b,if_pos c,if_pos d,if_true,
    if_neg ij.ne',and_self]

lemma duo_good (H : Heights I) (ij : i < j) (t u : Mu 3) : Good H (duo H i j t u) := by
  have ⟨a,b,c,d⟩ := duo_bounds H ij
  have ⟨ai,bi,aj,bj,wi,wj⟩ := duo_data H ij t u
  have off (k : I) (ki : k ≠ i) (kj : k ≠ j) := (reg_pair H ij ki kj).make
    (s:=duo H i j t u) ⟨rfl,rfl,by simp [duo,ki,kj]⟩
  have fi : F H (duo H i j t u) i = r (-H.h i) := by
    rw [F,ai,wi]; ext <;> simp [t.property]; ring
  have fj : F H (duo H i j t u) j = r (-H.h i) := by
    rw [F,aj,wj]; ext <;> simp [u.property]; ring
  have gi : G H (duo H i j t u) i = 0 := by
    rw [G,bi,wi]; ext <;> simp [t.property]; ring
  have gj : 0 < (G H (duo H i j t u) j).1 := by
    rw [G_fst,bj,wj,r_fst]
    dsimp; linarith [H.mono ij]
  have neg : (F H (duo H i j t u) i).1 ≤ 0 := by rw [fi,r_fst]; linarith [H.pos i]
  apply assemble
  · intro k
    by_cases e : k = i
    · subst k
      constructor
      · rw [ai]; exact link.const (ne_top_of_lt ij) a
      · rw [bi]; exact link.copy c
      rw [ai,bi,wi]
      right; right
      constructor
      · congr 1
        ext <;> simp
      simp only [Prod.fst_add,r_fst,Prod.fst_zero]
      linarith [H.high i,H.low i,H.pos i,H.big]
    by_cases e' : k = j
    · subst k
      constructor
      · rw [aj]; exact link.copy b
      · rw [bj]; exact link.copy d
      rw [aj,bj,wj]
      right; right
      constructor
      · congr 1
        ext <;> simp
      simp only [Prod.fst_add,r_fst,Prod.fst_zero]
      linarith [H.high i,H.low j,H.pos i,H.pos j,H.big]
    exact (off k e e').1
  · refine .inr (.inr (.inr ⟨i,j,ij.ne,fi.trans fj.symm,neg,
      neg.trans ((H.cp i).trans a).le,fun k => ?_⟩))
    by_cases e : k = i
    · subst k; exact le_rfl
    by_cases e' : k = j
    · subst k; rw [fi,fj]
    exact neg.trans (not_active (off k e e').2).1.le
  · right; left
    refine ⟨i,gi,show 0 ≤ H.c i - H.h i by linarith [H.mid i,H.low i],fun k => ?_⟩
    by_cases e : k = i
    · subst k; rw [gi]; exact le_rfl
    by_cases e' : k = j
    · subst k; exact gj.le
    exact (not_active (off k e e').2).2.le

lemma build_good (H : Heights I) (p : Label I) : Good H (build H p) := by
  rcases p with _|⟨i,t⟩|⟨i,t⟩|⟨⟨⟨i,j⟩,ij⟩,t,u⟩
  · exact base_good H
  · exact solo_good H i t
  · exact node_good H i t
  · exact duo_good H ij t u

end Cel
