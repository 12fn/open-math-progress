import Verify

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def partialCheck (q m : Nat) (C : List Word) (keep : Pair → Bool) : Bool :=
  C.length == m &&
  C.all (fun w => w.length == 5 && w.all fun x => decide (x < q)) &&
  (radix q ((q*q).log2+1) (C.flatMap ball) == (square q).filter keep)

def ExactPairs (q m : Nat) (C : List Word) (keep : Pair → Bool) : Prop :=
  C.length = m ∧ (∀ w ∈ C, w.length = 5 ∧ ∀ x ∈ w, x < q) ∧
    (C.flatMap ball).Perm ((square q).filter keep)

theorem checked {q m : Nat} {C : List Word} {f : Pair → Bool}
    (h : partialCheck q m C f = true) : ExactPairs q m C f := by
  simp only [partialCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  have hp := (radix_perm q ((q*q).log2+1) (C.flatMap ball)).symm
  rw [h.2] at hp
  exact ⟨h.1.1, h.1.2, hp⟩

def translate (q step count : Nat) (W : List Word) : List Word :=
  (List.range count).flatMap fun i => W.map fun w => w.map fun x => (x+i*step)%q

def oddWords : List Word := [[2,6,9,3,9],[1,9,6,1,2],[2,4,5,8,2],[0,4,7,9,4],[3,5,4,3,6],
  [3,7,2,7,1],[8,1,7,3,8],[5,9,7,5,0],[0,0,6,8,5],[8,6,6,4,0]]

def oddPairs (p : Pair) : Bool :=
  ![(0,1),(0,2),(0,3),(1,4),(1,5),(6,7),(8,9)].contains (min p.1 p.2, max p.1 p.2)

theorem oddIngredient : ExactPairs 10 10 oddWords oddPairs := by
  apply checked
  decide +kernel

def evenWords := translate 20 4 5 [[0,1,5,2,0],[1,10,1,13,9]]

def evenEdges := (evenWords.flatMap ball).filter (fun p => p.1 < p.2)
def evenPairs (p : Pair) : Bool :=
  if p.1 == p.2 then decide (p.1%4 < 2) else
    evenEdges.contains (min p.1 p.2, max p.1 p.2)

theorem evenIngredient : ExactPairs 20 10 evenWords evenPairs := by
  apply checked
  decide +kernel

theorem evenCounts : evenEdges.length = 40 ∧
    ((List.range 20).map fun i => (evenEdges.filter fun p => p.1 == i || p.2 == i).length)
    = [3,9,4,0,3,9,4,0,3,9,4,0,3,9,4,0,3,9,4,0] := by decide +kernel

theorem degreeFix : ExactPairs 11 11 (translate 11 1 11 [[0,1,6,3,10]]) (fun p => p.1 != p.2) := by
  apply checked
  decide +kernel

#print axioms oddIngredient
#print axioms evenIngredient
#print axioms evenCounts
#print axioms degreeFix
