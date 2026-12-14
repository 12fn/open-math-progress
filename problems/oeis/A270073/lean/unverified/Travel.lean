import Shears
namespace FourSquareRefinement.Path
open Point

inductive Letter
  | pose (s : Orient)
  | glide (j : ℤ) (i : Kind)
  deriving DecidableEq

def act (p : Point) : Letter → Point
  | .pose s => rotate p s
  | .glide j i => shear p j i

def energy : Letter → ℤ
  | .pose _ => 0
  | .glide j _ => j^2

def reverse : Letter → Letter
  | .pose s => .pose s
  | .glide j i => .glide (-j) i

lemma undoAct (p : Point) (a : Letter) : act (act p a) (reverse a)=p := by
  cases a with
  | pose s => exact rotateTwice p s
  | glide j i => exact undo p j i

lemma actQ (p : Point) (a : Letter) : (act p a).Q=p.Q := by
  cases a with
  | pose s => exact (invariants p s).1
  | glide j i => exact shearQ p j i

lemma actScale (p : Point) (k : ℤ) (a : Letter) :
    act (dilate k p) a=dilate k (act p a) := by
  cases a with
  | pose s => exact rotateDilate p k s
  | glide j i => exact shearScale p j k i

def travel (p : Point) (l : List Letter) := l.foldl act p

def Walk (R : ℤ) (m : ℕ) (p q : Point) :=
  ∃ l : List Letter, l.length ≤ m ∧ (∀ a ∈ l, energy a ≤ 4*R) ∧ travel p l=q

variable {R S : ℤ} {m r : ℕ} {p q u : Point}

lemma Walk.mono (h : Walk R m p q) (hs : R ≤ S) (hr : m ≤ r) : Walk S r p q := by
  obtain ⟨l,hl,he,hq⟩ := h
  exact ⟨l,hl.trans hr,fun a ha => (he a ha).trans (by omega),hq⟩

lemma Walk.trans (h : Walk R m p q) (g : Walk R r q u) : Walk R (m+r) p u := by
  obtain ⟨l,hl,he,rfl⟩ := h
  obtain ⟨k,hk,hf,rfl⟩ := g
  refine ⟨l++k,by rw [List.length_append]; omega,?_,by simp [travel]⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (he a) (hf a)

lemma pose (p : Point) (s : Orient) (h : 0 ≤ R) : Walk R 1 p (rotate p s) :=
  ⟨[.pose s],le_rfl,by simpa [energy] using (show 0 ≤ 4*R by omega),rfl⟩

lemma glide (p : Point) (j : ℤ) (i : Kind) (h : j^2 ≤ 4*R) :
    Walk R 1 p (shear p j i) :=
  ⟨[.glide j i],le_rfl,by simpa [energy],rfl⟩

lemma stay (p : Point) : Walk R m p p :=
  ⟨[],Nat.zero_le _,by simp,rfl⟩

lemma walkUndo (p : Point) (l : List Letter) :
    travel (travel p l) (l.reverse.map reverse)=p := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    simp only [travel,List.foldl_cons,List.reverse_cons,List.map_append,List.foldl_append,
      List.map_singleton,List.foldl_nil]
    exact (congrArg (fun v => act v (reverse a)) (ih (act p a))).trans (undoAct p a)

lemma Walk.symm (h : Walk R m p q) : Walk R m q p := by
  obtain ⟨l,hl,he,rfl⟩ := h
  refine ⟨l.reverse.map reverse,by simpa,?_,walkUndo p l⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have := he b (by simpa using hb)
  cases b <;> simpa [energy,reverse]

end FourSquareRefinement.Path
