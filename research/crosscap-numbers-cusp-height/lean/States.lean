import Std

/- A combinatorial state witness consists of a partition of the arc labels
into nonempty cycles. Its undirected edges, with multiplicity, must be
exactly the local smoothings. -/
namespace Crosscap

abbrev Crossing := Nat × Nat × Nat × Nat
abbrev PD := List Crossing
abbrev Edge := Nat × Nat
def edge (a b : Nat) : Edge := (min a b, max a b)

def localEdges (p : Crossing) (bit : Bool) : List Edge :=
  let (a,b,c,d) := p
  if bit then [edge a d, edge b c] else [edge a b, edge c d]

def smooth : PD → Nat → List Edge
  | [], _ => []
  | p::ps, m => localEdges p (m % 2 == 1) ++ smooth ps (m / 2)

def around (xs : List Nat) : List Edge :=
  (xs.zip (xs.rotateLeft 1)).map fun (a,b) => edge a b

-- In a traversal with labels 1 through n the incoming ends at
-- (a,b,c,d) are a and the predecessor from the overpassing pair.
def bad (n : Nat) (p : Crossing) (bit : Bool) : Bool :=
  let (a,b,_,d) := p
  let overIn := if b % n + 1 == d then b else d
  (localEdges p bit).contains (edge a overIn)

def conflict (n : Nat) : PD → Nat → Bool
  | [], _ => false
  | p::ps, m => bad n p (m % 2 == 1) || conflict n ps (m / 2)

def Witness (p : PD) (m : Nat) (cs : List (List Nat)) : Prop :=
  (∀ c ∈ cs, c ≠ []) ∧
  cs.flatten.Perm (List.range' 1 (2*p.length)) ∧
  (cs.flatMap around).Perm (smooth p m) ∧
  conflict (2*p.length) p m = true ∧
  p.length + 1 = cs.length + 4

section
variable {α : Type} (le : α → α → Bool)
def put (a : α) : List α → List α
  | [] => [a]
  | b::bs => if le a b then a::b::bs else b::put a bs

theorem put_perm (a : α) (l : List α) : (put le a l).Perm (a::l) := by
  induction l with
  | nil => exact .refl _
  | cons b bs ih =>
    rw [put]
    split
    · exact .refl _
    · exact (List.Perm.cons b ih).trans (.swap a b bs)

def sort : List α → List α
  | [] => []
  | a::as => put le a (sort as)

theorem sort_perm (a : List α) : (sort le a).Perm a := by
  induction a with
  | nil => exact .refl _
  | cons x xs ih => exact (put_perm le x _).trans (.cons x ih)

theorem unsort {a b : List α} (h : sort le a = sort le b) : a.Perm b := by
  have h' := (sort_perm le a).symm
  rw [h] at h'
  exact h'.trans (sort_perm le b)
end

def beforeEdge (a b : Edge) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

def diagram11 : PD :=
  [(6,2,7,1),(3,10,4,11),(14,8,15,7),(11,19,12,18),(22,16,1,15),
   (16,22,17,21),(17,13,18,12),(8,14,9,13),(5,20,6,21),(9,2,10,3),(19,4,20,5)]
def diagram12 : PD :=
  [(1,7,2,6),(3,8,4,9),(5,11,6,10),(7,16,8,17),(9,19,10,18),(24,12,1,11),
   (22,14,23,13),(20,16,21,15),(17,3,18,2),(19,4,20,5),(14,22,15,21),(12,24,13,23)]
def circles11 := [[1,7,15],[2,6,21,17,13,9],[3,10],[4,11,19],[5,20],[8,14],[12,18],[16,22]]
def circles12 := [[1,6,11],[2,7,17],[3,9,18],[4,8,16,20],[5,10,19],[12,24],[13,23],[14,22],[15,21]]

set_option maxHeartbeats 1000000

theorem state11 : Witness diagram11 0 circles11 := by
  refine ⟨?_, unsort (fun a b => a ≤ b) ?_, unsort beforeEdge ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem state12 : Witness diagram12 799 circles12 := by
  refine ⟨?_, unsort (fun a b => a ≤ b) ?_, unsort beforeEdge ?_, ?_, ?_⟩
  all_goals decide +kernel

-- H is a lower bound in thousandths of a unit, and cost is -χ.
theorem rank_bound (H cost b : Nat) (large : H > 12000)
    (packing : H ≤ 6000 * cost) (minimality : cost + 1 ≤ b) : 4 ≤ b := by
  omega

#print axioms state11
#print axioms state12
#print axioms rank_bound
end Crosscap
