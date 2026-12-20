import Data26

namespace MinCost26

abbrev Game := Nat × Nat
abbrev Round := List Game
abbrev Schedule := List Round

def teams := List.range 26
def pairs : List Game :=
  teams.flatMap fun i => (teams.filter (i < ·)).map (fun j => (i,j))

def endpoints (games : Round) := games.flatMap fun g => [g.1,g.2]
def unordered (g : Game) : Game := (min g.1 g.2, max g.1 g.2)
def meetings (s : Schedule) := s.flatten.map unordered

def Feasible (s : Schedule) : Prop :=
  s.length = 25 ∧ (∀ gs ∈ s, (endpoints gs).Perm teams) ∧ (meetings s).Perm pairs

def charge (r : Nat) (g : Game) : Nat :=
  (((costs.getD r []).getD g.1 []).getD g.2 0)

def total (s : Schedule) : Nat :=
  (s.zipIdx.map fun (gs,r) => (gs.map (charge r)).sum).sum

variable {α : Type}

def put (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: put le x ys

def reorder (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => put le x (reorder le xs)

theorem put_perm (le : α → α → Bool) (x : α) (l : List α) :
    (x :: l).Perm (put le x l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap y x ys).trans (.cons y ih)

theorem reorder_perm (l : List α) (le : α → α → Bool) :
    l.Perm (reorder le l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (ih.cons x).trans (put_perm le x _)

def checkRound (gs : Round) : Bool :=
  reorder (· ≤ ·) (endpoints gs) == teams
def checkSchedule (s : Schedule) : Bool :=
  s.length == 25 && s.all checkRound &&
  reorder (fun x y : Game => 26*x.1+x.2 ≤ 26*y.1+y.2) (meetings s) == pairs

theorem sound {s : Schedule} (h : checkSchedule s = true) : Feasible s := by
  simp only [checkSchedule, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    checkRound] at h
  refine ⟨h.1.1, ?_, ?_⟩
  · intro gs hg
    exact (reorder_perm (endpoints gs) (· ≤ ·)).trans
      (List.Perm.of_eq (h.1.2 gs hg))
  · exact (reorder_perm (meetings s) _).trans (List.Perm.of_eq h.2)

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem witnessFeasible : Feasible witness :=
  sound (by decide +kernel)
theorem witnessCost : total witness = 11712 := by decide +kernel

theorem publicFeasible : Feasible publicSchedule :=
  sound (by decide +kernel)
theorem publicCost : total publicSchedule = 15521 := by decide +kernel

theorem improvement : Feasible publicSchedule ∧ total publicSchedule = 15521 ∧
    ∃ s, Feasible s ∧ total s = 11712 ∧ total s < total publicSchedule := by
  refine ⟨publicFeasible, publicCost, witness, witnessFeasible, witnessCost, ?_⟩
  rw [witnessCost, publicCost]
  decide +kernel

#print axioms improvement
end MinCost26
