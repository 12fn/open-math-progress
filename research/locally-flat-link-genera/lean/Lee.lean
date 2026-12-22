import Diagram
namespace Annuli

def linkArcs (v : List Nat) (a b : Int) : List Nat :=
  let x := v.getD a.natAbs 0
  let y := v.getD b.natAbs 0
  v.map fun u => if u == x || u == y then min x y else u

def cube (D : Mat) (rev : Int) (b : Nat) : List Nat :=
  (List.range D.length).foldl (fun v i =>
    let row := D.getD i []
    let r := fun j => row.getD j 0
    if b.testBit i == (rev == 1) then
      linkArcs (linkArcs v (r 0) (r 3)) (r 2) (r 1)
    else linkArcs (linkArcs v (r 0) (r 1)) (r 2) (r 3))
    (List.range (2*D.length+1))

def leastArcs (v : List Nat) :=
  ((List.range v.length).drop 1).filter fun i => v.getD i 0 == i

def ones (n b : Nat) := ((List.range n).filter b.testBit).length

def orientedMask (s : Vec) (rev : Int) : Nat :=
  ((List.range s.length).map fun i =>
    if s.getD i 0 * rev < 0 then 2^i else 0).sum

def reversedMask (D : Mat) (b other : Nat) (flip : Nat) : Bool :=
  (List.range D.length).all fun i =>
    let c := D.getD i []
    let f := fun j => flip.testBit (c.getD j 0).natAbs
    f 0 == f 2 && f 1 == f 3 && (f 0 != f 1) == (b.testBit i != other.testBit i)

abbrev ErrorTerms := List (Nat × Int)

def boundary (D : Mat) (rev : Int) (m w : Nat) (index : Int) (a : Int) (flip : Nat) (M : Nat) :
    Option ErrorTerms := do
  let n := D.length
  guard (a.natAbs == 1)
  if index < 0 then
    let b := index.natAbs-1
    guard (b < 2^n && b != M && ones n b == w && reversedMask D M b flip)
    guard ((leastArcs (cube D rev b)).length == m)
    return [(b,a)]
  else
    let b := index.natAbs % 2^n
    let l := index.natAbs / 2^n
    let v := cube D rev b
    let cs := leastArcs v
    guard (ones n b + 1 == w && l ≤ cs.length && cs.length+1 == m+(if l == 0 then 0 else 2))
    let mut terms := []
    for i in List.range n do
      if !b.testBit i then
        let t := b+2^i
        let row := D.getD i []
        let left := v.getD (row.getD 0 0).natAbs 0
        let right := v.getD (row.getD 2 0).natAbs 0
        let h := if left == right then cs.length+1 else cs.length-1
        guard (h ≤ m)
        if h == m then
          let z := cs.getD (l-1) 0
          if l == 0 || z == left || z == right then
            terms := (t, a*(-1)^ones i b) :: terms
    return terms

def lee (D : Mat) (s : Vec) (r G : Nat) (rev : Int) (steps : List (Int × Int × Nat)) : Bool :=
  let M := orientedMask s rev
  let m := (leastArcs (cube D rev M)).length
  let T := (2*G+r : Nat)
  let low := s.sum * rev - Int.ofNat m
  rev.natAbs == 1 && s.length == D.length &&
  if steps.isEmpty then low + 2 ≥ Int.ofNat T
  else low + 4 == Int.ofNat T &&
    match steps.mapM (fun (b,a,f) => boundary D rev m (ones D.length M) b a f M) with
    | none => false
    | some xs =>
      let err : ErrorTerms := (M,1)::xs.flatten
      err.all fun (t,_) => ((err.filter fun p => p.1 == t).map Prod.snd).sum == 0
end Annuli
