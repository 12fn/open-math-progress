import Verify
namespace Annuli
def atPort (row : Vec) (h : Int) : Int := row.getD (h.natAbs-1) 0

def oriented (D : Mat) (signs : Vec) (lengths : List Nat) : Bool :=
  let next := fun (i : Int) => (lengths.foldl (fun (p : Nat × Int) n =>
      if i == Int.ofNat (p.1 + n) then (p.1+n,Int.ofNat p.1+1)
      else (p.1+n,p.2)) (0,i+1)).2
  let ends := List.zipWith (fun (r : Vec) (s : Int) =>
    let over := if s == 1 then r.getD 3 0 else r.getD 1 0
    [r.getD 0 0, over]) D signs
  signs.length == D.length && lengths.all (· > 0) && lengths.sum == 2*D.length &&
  (List.range lengths.sum).all (fun i => ends.flatten.contains (Int.ofNat i + 1)) &&
  (List.zipWith (fun (r : Vec) (s : Int) =>
    r.length == 4 && s.natAbs == 1 && next (r.getD 0 0) == r.getD 2 0 &&
     if s == 1 then next (r.getD 3 0) == r.getD 1 0
     else next (r.getD 1 0) == r.getD 3 0) D signs).all id

def smoothCheck (D : Mat) (s : Vec) (C : Mat) : Bool :=
  let edge := fun (h : Int) (first : Bool) =>
    let r := D.getD (h.natAbs-1) []
    if h > 0 then
      if first then r.getD 0 0 else r.getD (if atPort s h == 1 then 1 else 3) 0
    else
      if first then r.getD (if atPort s h == 1 then 3 else 1) 0 else r.getD 2 0
  C.flatten.length == 2*D.length &&
  (List.range D.length).all (fun i =>
    C.flatten.contains (Int.ofNat i+1) && C.flatten.contains (-(Int.ofNat i+1))) &&
  C.all fun c => !c.isEmpty &&
    (List.zipWith (fun a b => edge a false == edge b true) c (c.tail ++ c.take 1)).all id

def mark (c x : Vec) := c.map fun h => h.sign * atPort x h
def validBasis (C B : Mat) (m : Nat) (free : List Nat) : Bool :=
  let n := B.length
  n+C.length == m+1 && free.all (· < m) && free.length == n &&
  (List.range n).all fun i =>
    let x := B.getD i []
    x.length == m && x.all (fun a => a.natAbs ≤ 1) &&
    (List.range n).all (fun j => x.getD (free.getD j m) 0 == (if i==j then 1 else 0)) &&
    C.all fun c =>
      let v := mark c x
      v.sum == 0 && (v.map Int.natAbs).sum ≤ 2

def localTerm (c s x y : Vec) : Int × Int :=
  let a := mark c x
  let b := mark c y
  let p := a.findIdx (· != 0)
  let q := b.findIdx (· != 0)
  if p == c.length || q == c.length then (0,0)
  else
    let side := fun i => (c.getD i 0).sign * atPort s (c.getD i 0)
    let J := ((List.range c.length).map fun i =>
      a.getD i 0 * (b.drop (i+1)).sum - b.getD i 0 * (a.drop (i+1)).sum).sum
    (J, if side p == side q then 0 else side p)

def fourPair (s : Vec) (C : Mat) (x y : Vec) : Int :=
  let terms := C.map fun c => localTerm c s x y
  let j := (terms.map Prod.fst).sum
  let o := (terms.map Prod.snd).sum
  if o == 0 then j - 2 * dot s (List.zipWith (· * ·) x y)
  else if o == 1 then 0 else 2*j

def diagram (D : Mat) (s : Vec) (lengths : List Nat) (C B : Mat) (free : List Nat) (V : Mat) : Bool :=
  oriented D s lengths && smoothCheck D s C && validBasis C B D.length free &&
   (B.map fun x => B.map fun y => fourPair s C x y) == V.map (fun r => r.map (4 * ·))
end Annuli
