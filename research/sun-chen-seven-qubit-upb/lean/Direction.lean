import Verify
namespace UPB
namespace Direction
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

/- Modular, unnormalized elimination. Work with rows which initially are
the excluded sender vectors. Start the nullspace with a coordinate basis.
Each equation with a pivot cuts its dimension by one. -/
abbrev Vec := List ℕ
def m : ℕ := 1000003

def dotM (x y : Vec) := (x.zipWith (· * ·) y).sum % m

def reduce (a b : ℕ) (p q : Vec) : Vec :=
  p.zipWith (fun u v => (a*v + (m-b)*u) % m) q

def basis (d : ℕ) : List Vec :=
  (List.range d).map fun i => (List.range d).map fun j => if i == j then 1 else 0

def restrict (vs : List Vec) (x : Vec) : List Vec :=
  match vs.find? (fun p => dotM x p != 0) with
  | none => vs
  | some p =>
    let a := dotM x p
    (vs.erase p).map fun q =>
      let b := dotM x q
      if b == 0 then q else reduce a b p q

def indep (vs : List Vec) (d : ℕ) : Bool :=
  (vs.foldl restrict (basis d)).length + vs.length == d

def coords (s : List ℕ) (i : Row) : Vec :=
  (s.foldr (fun c acc =>
    let u := ray good c i
    acc.map (u.1 * ·) ++ acc.map (u.2 * ·)) [1]).map fun z => (z % (m : ℤ)).toNat

def canAdd (s : List ℕ) (t : List Row) (i : Row) :=
  t.all fun j => second s i j == 0

def maxSets (s : List ℕ) (r : Row) : List (List Row) :=
  let choices := allRows.filter (canAdd s [r])
  let subsets := choices.foldl (fun sets i =>
    sets ++ (sets.filter fun t => canAdd s t i).map (i :: ·)) [[r]]
  subsets.filter fun t => !(choices.any (canAdd s t))

def aug (s : List ℕ) (r : Row) : Bool :=
  let d := 2^s.length
  let ns := (maxSets s r).flatMap fun t =>
    let outside := allRows.filter (fun i => !(t.contains i))
    (outside.map (coords s)).foldl restrict (basis d)
  indep (coords s r :: ns) d

def verify (p : List ℕ × ℕ) : Bool :=
  if h : p.2 < 11 then aug p.1 ⟨p.2,h⟩ else false

theorem complete : (sites.sublists.filter (fun s => 1 ≤ s.length && s.length ≤ 3)).all
    (fun s => (anchors.map Prod.fst).contains s) := by decide +kernel

theorem modulus : Nat.Prime m := by
  unfold m
  rw [Nat.prime_def_minFac]
  decide +kernel

theorem success : anchors.all verify := by decide +kernel
end Direction
end UPB
#print axioms UPB.Direction.complete
#print axioms UPB.Direction.modulus
#print axioms UPB.Direction.success
