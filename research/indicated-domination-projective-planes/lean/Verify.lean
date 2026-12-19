import Chart
open Finset
namespace Indicated
variable {q : ℕ}

inductive Tree (q : ℕ)
  | leaf
  | pt (a : Idx q) (self : Tree q) (others : Idx q → Tree q)
  | ln (b : Idx q) (self : Tree q) (others : Idx q → Tree q)

abbrev Cells (q : ℕ) := List (Idx q)
def dropOne (X : Cells q) (a : Idx q) := X.filter fun i => i != a
def afterPoint (Y : Cells q) (a : Idx q) := Y.filter fun j => !(onBoard a j)
def afterLine (X : Cells q) (b : Idx q) := X.filter fun i => !(onBoard i b)

/-- All response labels range over the full side L, including dominated vertices. -/
def verify (L : Cells q) : ℕ → Cells q → Cells q → Tree q → Bool
  | 0, X, Y, _ => X.isEmpty && Y.isEmpty
  | k+1, X, Y, .leaf => X.length + Y.length ≤ k+1
  | k+1, X, Y, .pt a r f =>
    X.contains a && verify L k (dropOne X a) (afterPoint Y a) r &&
      L.all fun b => !(onBoard a b) ||
        verify L k (afterLine X b) (dropOne Y b) (f b)
  | k+1, X, Y, .ln b r f =>
    Y.contains b && verify L k (afterLine X b) (dropOne Y b) r &&
      L.all fun a => !(onBoard a b) ||
        verify L k (dropOne X a) (afterPoint Y a) (f a)

namespace Plane.Chart
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {D : Plane A B q} (C : D.Chart)

def vals (p : Idx q → A) (X : Cells q) : Finset A := X.toFinset.image p

omit [Fintype A] in
lemma contains_val (p : Idx q → A) {X : Cells q} {a : Idx q}
    (h : a ∈ X) : p a ∈ vals p X :=
  mem_image.mpr ⟨a,List.mem_toFinset.mpr h,rfl⟩

omit [Fintype A] in
lemma size (p : Idx q → A) (X : Cells q) : (vals p X).card ≤ X.length :=
  card_image_le.trans (List.toFinset_card_le X)

omit [Fintype A] in
lemma er (p : Idx q → A) (inj : Function.Injective p) (X : Cells q) (a : Idx q) :
    vals p (dropOne X a) = (vals p X).erase (p a) := by
  ext x
  simp only [vals,dropOne,mem_image,List.mem_toFinset,List.mem_filter,bne_iff_ne,mem_erase]
  constructor
  · rintro ⟨i,⟨hi,hn⟩,rfl⟩
    exact ⟨inj.ne hn,i,hi,rfl⟩
  · rintro ⟨hn,i,hi,rfl⟩
    exact ⟨i,⟨hi,fun h => hn (congrArg p h)⟩,rfl⟩

lemma pts (X : Cells q) (b : Idx q) :
    vals C.p (afterLine X b) = vals C.p X \ D.line (C.l b) := by
  ext x
  simp only [vals,afterLine,mem_image,List.mem_toFinset,List.mem_filter,mem_sdiff]
  constructor
  · rintro ⟨i,⟨hi,hn⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,by simpa [C.rel] using hn⟩
  · rintro ⟨⟨i,hi,rfl⟩,hn⟩
    exact ⟨i,⟨hi,by simpa [C.rel] using hn⟩,rfl⟩

lemma lns (Y : Cells q) (a : Idx q) :
    vals C.l (afterPoint Y a) = vals C.l Y \ D.star (C.p a) := by
  ext x
  simp only [vals,afterPoint,mem_image,List.mem_toFinset,List.mem_filter,mem_sdiff]
  constructor
  · rintro ⟨j,⟨hj,hn⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,by simpa [D.inc,C.rel] using hn⟩
  · rintro ⟨⟨j,hj,rfl⟩,hn⟩
    exact ⟨j,⟨hj,by simpa [D.inc,C.rel] using hn⟩,rfl⟩

lemma sound {L X Y : Cells q} {k : ℕ} {r : Tree q}
    (full : ∀ i, i ∈ L) (ok : verify L k X Y r = true) :
    D.Wins (vals C.p X) (vals C.l Y) k := by
  induction k generalizing X Y r with
  | zero =>
    simp [verify] at ok
    rw [ok.1,ok.2]
    simpa [vals] using (Plane.Wins.done (D := D) (k := 0))
  | succ k ih =>
    cases r with
    | leaf =>
      simp only [verify,decide_eq_true_eq] at ok
      exact cleanup ((Nat.add_le_add (size C.p X) (size C.l Y)).trans ok)
    | pt a r f =>
      simp only [verify,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at ok
      refine .point (C.p a) (contains_val _ ok.1.1) ?_ ?_
      · rw [← er C.p C.bp.1, ← C.lns]
        exact ih ok.1.2
      · intro b hb
        obtain ⟨j,rfl⟩ := C.bl.2 b
        have hon := (C.rel a j).mp ((D.inc _ _).mp hb)
        rw [← C.pts, ← er C.l C.bl.1]
        exact ih (r := f j) (by simpa [hon] using ok.2 j (full j))
    | ln b r f =>
      simp only [verify,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at ok
      refine .line (C.l b) (contains_val _ ok.1.1) ?_ ?_
      · rw [← C.pts, ← er C.l C.bl.1]
        exact ih ok.1.2
      · intro a ha
        obtain ⟨i,rfl⟩ := C.bp.2 a
        have hon := (C.rel i b).mp ha
        rw [← er C.p C.bp.1, ← C.lns]
        exact ih (r := f i) (by simpa [hon] using ok.2 i (full i))

lemma of_tree (D : Plane A B q) (sm : q = 2 ∨ q = 3) (L : Cells q) (k : ℕ)
    (r : Tree q) (full : ∀ i, i ∈ L) (ok : verify L k L L r = true) :
    D.Wins univ univ k := by
  obtain ⟨C⟩ := D.small_chart sm
  have h := C.sound full ok
  have eq {U : Type} [Fintype U] [DecidableEq U] (p : Idx q → U) (sur : Function.Surjective p) :
      vals p L = univ := by
    apply eq_univ_of_forall
    intro u
    obtain ⟨i,rfl⟩ := sur u
    exact contains_val _ (full i)
  rwa [eq _ C.bp.2,eq _ C.bl.2] at h

end Plane.Chart
end Indicated
